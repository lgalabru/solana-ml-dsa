# solana-ml-dsa: ML-DSA (FIPS 204) signature verification on Solana.
# Needs elan (Lean), Surfpool, the Solana CLI, Python 3, and the lean-svm fork at ../lgalabru.
set shell := ["bash", "-euc"]

# NIST's ACVP vectors, pinned by commit and content hash (see scripts/acvp/vectors/SOURCE).
acvp_commit := "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
acvp_sha256 := "4854f7925098fab1a5d934ad9d18c7173588257fded326749977630d5fe9173a"
acvp_url := "https://raw.githubusercontent.com/usnistgov/ACVP-Server/" + acvp_commit + "/gen-val/json-files/ML-DSA-sigVer-FIPS204/internalProjection.json"

# The surfnet the runbooks target (txtx.yml, environment `localnet`), and the throwaway key that
# pays there: made by `just program`, funded by the runbooks' own cheatcodes, never a real wallet.
rpc_url := "http://127.0.0.1:8899"
# The vectors runbook sends v1 transactions, which need a Surfpool built with txtx's v1 support
# (solana-foundation/txtx#435) until a release includes it: point SURFPOOL at it.
surfpool := env("SURFPOOL", "surfpool")
# devnet's public RPC is load balanced and rate limited: a run can fail on "Blockhash not found"
# or 429s. Set DEVNET_RPC_URL to a provider's devnet endpoint (it may hold an API key, so the
# runbooks read it from txtx.local.yml, generated and ignored by Git, never from txtx.yml).
public_devnet_rpc_url := "https://api.devnet.solana.com"
devnet_rpc_url := env("DEVNET_RPC_URL", public_devnet_rpc_url)
# What a full devnet run costs (see `fund-devnet`), rounded up.
devnet_lamports_min := "4000000000"
payer := "build/payer-keypair.json"
# A second throwaway key, funded the same way, whose writes to the buffers must be refused.
intruder := "build/intruder-keypair.json"

default:
    @just --list

# Build the specification, its tests and the program, with warnings as errors.
build:
    lake --wfail build

# Run the FIPS 204 specification against NIST's ACVP vectors (ML-DSA-44, ML-DSA-65 and ML-DSA-87).
test-spec: build
    lake exe ml-dsa-acvp scripts/acvp/vectors/ml-dsa-sigver.json

# Compile the program to sBPF (default and certified builds); make the program and payer keys once.
program: build
    mkdir -p build
    lake exe lean-svm build MlDsaProgram.Verifier MlDsaProgram.entrypoint -o build/ml_dsa.so
    lake exe lean-svm build MlDsaProgram.Verifier MlDsaProgram.entrypoint -o build/ml_dsa.cert.so --certify
    test -f build/ml_dsa-keypair.json || solana-keygen new --no-bip39-passphrase --silent -o build/ml_dsa-keypair.json
    test -f {{payer}} || solana-keygen new --no-bip39-passphrase --silent -o {{payer}}
    test -f {{intruder}} || solana-keygen new --no-bip39-passphrase --silent -o {{intruder}}

# Start a local surfnet for the runbooks (foreground; stop with Ctrl-C).
surfnet:
    {{surfpool}} start --ci --offline --features-all --no-deploy

# Deploy the certified build (runbooks/deployment). On localnet it funds its own payer; on devnet,
# the payer must hold devnet SOL first (`just fund-devnet`).
deploy env="localnet": program
    {{surfpool}} run deployment -u --env {{env}}

# Check that the throwaway payer holds enough devnet SOL for a full run; if not, print where to
# send it. A run needs about 4 SOL while it runs: 2.45 for the 16 key accounts' rent and 0.8 for
# the 15 buffers' (both returned when the runbook closes them), 0.3 for the deployment, 0.01 for
# the intruder and the fees. The RPC faucet is closed on devnet, so the SOL comes from
# https://faucet.solana.com or from a devnet wallet of yours.
fund-devnet: program
    @address="$(solana-keygen pubkey {{payer}})"; \
    lamports="$(curl -sf -X POST -H 'content-type: application/json' -d "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"getBalance\",\"params\":[\"$address\"]}" "{{devnet_rpc_url}}" | python3 -I -c 'import json,sys; print(json.load(sys.stdin)["result"]["value"])')"; \
    echo "payer $address holds $lamports lamports on devnet (a run needs {{devnet_lamports_min}})"; \
    if [ "$lamports" -lt {{devnet_lamports_min}} ]; then echo "send devnet SOL to $address, e.g. from https://faucet.solana.com"; exit 1; fi

# Generate the vectors runbook (runbooks/vectors) from NIST's ML-DSA-44 vectors.
runbooks: program
    python3 -I scripts/acvp/runbook.py scripts/acvp/vectors/ml-dsa-sigver.json build/ml_dsa-keypair.json "{{payer}}" "{{intruder}}" runbooks/vectors

# Deploy, send every vector to the surfnet, and check each outcome against NIST's verdict.
# Starts a surfnet for the run if none is listening.
test-surfnet: program runbooks
    started=""; \
    if ! curl -sf -X POST -H 'content-type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' "{{rpc_url}}" >/dev/null; then \
        {{surfpool}} start --ci --offline --features-all --no-deploy >build/surfnet.log 2>&1 & started=$!; \
        for _ in $(seq 1 60); do curl -sf -X POST -H 'content-type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' "{{rpc_url}}" >/dev/null && break; sleep 1; done; \
    fi; \
    trap '[ -n "$started" ] && kill "$started"' EXIT; \
    {{surfpool}} run deployment -u --env localnet; \
    {{surfpool}} run vectors -u --env localnet --output-json build/runbook-out; \
    python3 -I scripts/acvp/check.py scripts/acvp/vectors/ml-dsa-sigver.json "$(ls -t build/runbook-out/localnet/vectors_*.json | head -1)" "{{rpc_url}}"

# Deploy to devnet, send every vector there, check each outcome, and publish the results table in
# README.md (only if every outcome agrees with NIST).
test-devnet: fund-devnet runbooks
    @sed 's|{{public_devnet_rpc_url}}|{{devnet_rpc_url}}|' txtx.yml > txtx.local.yml
    {{surfpool}} run deployment -u --env devnet -m txtx.local.yml
    {{surfpool}} run vectors -u --env devnet -m txtx.local.yml --output-json build/runbook-out
    @python3 -I scripts/acvp/check.py scripts/acvp/vectors/ml-dsa-sigver.json "$(ls -t build/runbook-out/devnet/vectors_*.json | head -1)" "{{devnet_rpc_url}}" --cluster devnet --readme README.md --program-id "$(solana-keygen pubkey build/ml_dsa-keypair.json)"

# Everything: the specification, then the program on a surfnet.
test: test-spec test-surfnet

# Re-fetch NIST's file at the pinned commit, check its hash, and regenerate the vectors.
vectors:
    tmp="$(mktemp -d)"; \
    curl -sSfL "{{acvp_url}}" -o "$tmp/internalProjection.json"; \
    echo "{{acvp_sha256}}  $tmp/internalProjection.json" | shasum -a 256 -c -; \
    python3 -I scripts/acvp/extract.py "$tmp/internalProjection.json" scripts/acvp/vectors/ml-dsa-sigver.json
