"""Generate Lean proofs of the prime certificates and the weighted inequalities.

Requires SymPy 1.14.0. All arithmetic witnesses are checked by Lean.
The computation uses only the fixed bound and no tables of external data.
"""
from functools import lru_cache
from pathlib import Path
import argparse
import hashlib
import json

import sympy


LIMIT = 10**12


@lru_cache(None)
def factor(n):
    return {int(p): int(e) for p, e in sympy.factorint(n).items()}


def factors(p, e):
    return factor((p**(e + 1) - 1) // (p - 1))


def table():
    # The exponent-two case is infinite. Only outputs of higher powers
    # in the class 2 mod 3 require additional entries.
    edges = {}
    for p in sympy.primerange(5, 10001):
        e = 4
        while p**(e - 1) <= LIMIT:
            if p % 3 != 1 or e % 3 != 2:
                edges[p, e] = factors(p, e)
            e += 2
    keys = {p for p, e in edges}
    for fs in edges.values():
        keys.update(q for q in fs if q % 3 == 2)
    for p in sorted(keys):
        if p % 3 == 2:
            edges[p, 2] = factors(p, 2)

    # Compute the least positive integer solution by monotone iteration.
    weights = dict.fromkeys(keys, 1)
    for _ in range(100):
        changed = False
        for (p, e), fs in edges.items():
            out = sum(weights.get(q, 0) * k for q, k in fs.items())
            need = out // e + 1
            if weights[p] < need:
                weights[p] = need
                changed = True
        if not changed:
            return weights, edges
    raise ValueError("The iteration has not stabilized")


def expand(fs):
    return [p for p in sorted(fs) for _ in range(fs[p])]


def digits(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def witnesses(xs):
    return "".join(f"(head pr{q} " for q in xs) + "empty" + ")" * len(xs)


def prime_proof(p):
    if p == 2:
        return "theorem pr2 : Nat.Prime 2 := Nat.prime_two"
    fs = factor(p - 1)
    xs = expand(fs)
    a = next(b for b in range(2, p) if all(pow(b, (p - 1) // q, p) != 1 for q in fs))
    return (f"theorem pr{p} : Nat.Prime {p} :=\n"
            f"  lucas {p} {a} {p.bit_length()} {digits(xs)}\n"
            f"    {witnesses(xs)} (by decide +kernel)")


def all_primes(edges):
    required = set()

    def add(p):
        if p in required:
            return
        required.add(p)
        for q in factor(p - 1):
            add(q)

    for fs in edges.values():
        for p in fs:
            add(p)
    return sorted(required)


def checks(weights, edges):
    tree = []
    jobs = []

    def node(keys, low, high):
        if not keys:
            # Supply a proper divisor of every skipped base up to the cube root.
            xs = []
            p = low
            while p**3 <= LIMIT and (high == 0 or p < high):
                xs.append(min(factor(p)))
                p += 1
            return ".tip", f"(leaf mu {LIMIT} {low} {high} {digits(xs)} (by decide +kernel))"
        j = len(keys) // 2
        p = keys[j]
        left, hl = node(keys[:j], low, p)
        right, hr = node(keys[j + 1:], p + 1, high)
        tree.append(f"def t{p} : Table := .atKey {p} {weights[p]} {left} {right}")
        jobs.append((p, low, high, hl, hr))
        return f"t{p}", f"cover{p}"

    top, cert = node(sorted(weights), 5, 0)
    tree.append(f"\ndef mu := rank {top}")
    rows = []
    for p, low, high, left, right in jobs:
        terms = []
        e = 2
        while e == 2 or p**(e - 1) <= LIMIT:
            if (p - 1) % 3 == 0 and (e + 1) % 3 == 0:
                s = f"(barred mu {p} {e} (by decide +kernel))"
            else:
                fs = expand(edges[p, e])
                s = f"(row mu {p} {e} {digits(fs)} {witnesses(fs)} (by decide +kernel))"
            terms.append(f"(push mu {LIMIT} {p} {e} (by decide +kernel) {s}")
            e += 2
        terms.append(f"(finish mu {LIMIT} {p} {e} (by decide +kernel))" + ")" * len(terms))
        body = "\n    ".join(terms)
        rows.append(f"theorem cover{p} : Covers mu {LIMIT} {low} {high} t{p} :=\n"
                    f"  branch mu {LIMIT} {low} {high} {p} {weights[p]}\n"
                    f"    {body}\n    {left} {right}")
    final = f"theorem verified : Verified {LIMIT} mu := root {LIMIT} {top} {cert}"
    return "\n".join(tree), rows, final


def generate(folder):
    folder = Path(folder)
    folder.mkdir(parents=True, exist_ok=True)
    last = "SigmaSandpiperCheckAll"
    hashes = {}

    def emit(suffix, body, key):
        nonlocal last
        name = "SigmaSandpiper" + suffix
        text = f"""import {last}

namespace SigmaSandpiper.Trillion
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

{body.strip()}

#print axioms {key}
end SigmaSandpiper.Trillion
"""
        (folder / (name + ".lean")).write_text(text)
        hashes[name] = hashlib.sha256(text.encode()).hexdigest()
        last = name

    def group(decls, batch, tag):
        for i in range(0, len(decls), batch):
            part = decls[i:i + batch]
            emit(f"{tag}{i//batch:02d}", "\n".join(part), part[-1].split()[1])

    weights, edges = table()
    primes = all_primes(edges)
    print(len(primes), "prime proofs,", len(weights), "keys,", len(edges), "factorizations", flush=True)
    group([prime_proof(p) for p in primes], 384, "P")
    tree, rows, final = checks(weights, edges)
    emit("Data", tree, "mu")
    group(rows, 160, "C")
    emit("TrillionAll", final, "verified")
    expected = json.loads(Path(__file__).with_name("sandpiper-certs.json").read_text())
    if expected != hashes:
        bad = [n for n in set(hashes) | set(expected) if expected.get(n) != hashes.get(n)]
        raise ValueError("Source mismatch in " + ", ".join(sorted(bad)))
    print(len(hashes), "generated source hashes matched", flush=True)
    return hashes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    generate(parser.parse_args().folder)
