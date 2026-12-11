#!/usr/bin/env python3
"""Select ML-DSA signature-verification vectors from NIST's ACVP files.

NIST publishes the official ML-DSA (FIPS 204) test vectors in the ACVP-Server repository,
`gen-val/json-files/ML-DSA-sigVer-FIPS204/internalProjection.json`. That file holds every
parameter set and interface with the expected verdicts. This script keeps the interfaces this
project implements and writes them as one flat JSON array.

Usage: extract.py <internalProjection.json> <out.json>
"""

import json
import sys

PARAMETER_SETS = ("ML-DSA-44", "ML-DSA-65", "ML-DSA-87")
# `external`/`pure` is ML-DSA.Verify (FIPS 204 Algorithm 3); `internal` is ML-DSA.Verify_internal
# (Algorithm 8), given either M′ or, with `externalMu`, μ itself. Pre-hash groups need SHA-2 and
# SHA-3 variants this project does not implement.
INTERFACES = {("external", "pure", False): "pure", ("internal", "none", False): "internal",
              ("internal", "none", True): "mu"}
# The NIST file is a few megabytes; refuse anything far larger rather than read it whole.
SOURCE_BYTES_MAX = 128 * 1024 * 1024


def main() -> int:
    if len(sys.argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    source_path, out_path = sys.argv[1], sys.argv[2]
    with open(source_path, "rb") as handle:
        raw = handle.read(SOURCE_BYTES_MAX + 1)
    if len(raw) > SOURCE_BYTES_MAX:
        print(f"refusing: {source_path} is larger than {SOURCE_BYTES_MAX} bytes", file=sys.stderr)
        return 1
    source = json.loads(raw)
    if (source.get("algorithm"), source.get("mode"), source.get("revision")) != ("ML-DSA", "sigVer", "FIPS204"):
        print("refusing: not an ML-DSA FIPS 204 sigVer file", file=sys.stderr)
        return 1

    vectors = []
    for group in source["testGroups"]:
        key = (group["signatureInterface"], group["preHash"], bool(group.get("externalMu", False)))
        if group["parameterSet"] not in PARAMETER_SETS or key not in INTERFACES:
            continue
        for test in group["tests"]:
            vectors.append({
                "tcId": test["tcId"],
                "parameterSet": group["parameterSet"],
                "interface": INTERFACES[key],
                "valid": test["testPassed"],
                "reason": test["reason"],
                "pk": test["pk"].lower(),
                "context": test.get("context", "").lower(),
                "message": test.get("message", "").lower(),
                "mu": test.get("mu", "").lower(),
                "signature": test["signature"].lower(),
            })

    for parameter_set in PARAMETER_SETS:
        for interface in INTERFACES.values():
            selected = [v for v in vectors if v["parameterSet"] == parameter_set and v["interface"] == interface]
            assert selected, f"no {interface} vectors for {parameter_set}: the file format changed"
            assert any(v["valid"] for v in selected), f"no valid {interface} vector for {parameter_set}"

    vectors.sort(key=lambda v: v["tcId"])
    with open(out_path, "w") as handle:
        json.dump(vectors, handle, indent=1)
        handle.write("\n")
    valid = sum(v["valid"] for v in vectors)
    print(f"{len(vectors)} vectors ({valid} valid) -> {out_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
