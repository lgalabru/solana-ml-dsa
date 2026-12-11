# ACVP

NIST's official ML-DSA test vectors, from its Automated Cryptographic Validation Protocol, and the
scripts that use them.

| Path | What | Run |
|---|---|---|
| [`vectors/ml-dsa-sigver.json`](vectors/ml-dsa-sigver.json) | The ML-DSA-44, -65 and -87 signature-verification vectors: pure, internal and external-μ interfaces (135; 27 valid) | — |
| [`vectors/SOURCE`](vectors/SOURCE) | Where they come from: repository, commit, file and its SHA-256 | — |
| [`extract.py`](extract.py) | Selects those vectors from NIST's file | `just vectors` |
| [`runbook.py`](runbook.py) | Writes the Surfpool `vectors` runbook from the ML-DSA-44 pure ones | `just runbooks` |
| [`check.py`](check.py) | Compares each `Verify` on the cluster with NIST's verdict; reports CU | `just test-surfnet` |

The specification runs the same file directly: `just test-spec`.
