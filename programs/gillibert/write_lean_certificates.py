#!/usr/bin/env python3
"""Translate the order-12 JSONL artifact into batches of Lean kernel checks."""

import argparse
import json
from pathlib import Path


def encode(vertices):
    return 'decodeVertices "' + "".join(chr(ord("A") + v) for v in vertices) + '"'


def case(obj):
    rotations, reflections, paths = obj["r"], obj["f"], obj["paths"]
    degree = 2 * len(rotations) - (6 in rotations) + len(reflections)
    k, rem = divmod(2 * 23 * sum(w for w, _ in paths), degree)
    if rem:
        raise ValueError("non-integral edge multiplicity")
    generators = encode(rotations + [12 + a for a in reflections])
    terms = ", ".join(f"({weight}, {encode(path)})" for weight, path in paths)
    return f"  ⟨{generators}, [{terms}], {k}⟩"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    cases = list(map(json.loads, args.certificates.read_text().splitlines()))
    with args.output.open("w") as out:
        print("import DihedralCertificates\n\nnamespace Gillibert\n", file=out)
        for i, start in enumerate(range(0, len(cases), 8)):
            batch = cases[start:start + 8]
            print(f"def batch{i} : List DihedralCertificate := [", file=out)
            print(",\n".join(map(case, batch)) + "]\n", file=out)
            print(f"set_option maxRecDepth 4096 in\nset_option maxHeartbeats 8000000 in\n"
                  f"theorem fair_batch{i} : ∀ c ∈ batch{i}, FairTraversal c.toGraph :=\n"
                  f"  DihedralCertificate.fair_of_certificates batch{i} (by decide +kernel)\n",
                  file=out)
        for i in range((len(cases) + 7) // 8):
            print(f"#print axioms fair_batch{i}", file=out)
        print("\nend Gillibert", file=out)


if __name__ == "__main__":
    main()
