"""Generate the certificates for the unbounded exponent test.

Use the same arithmetic witnesses as Sandpiper. The checks in the generated
modules cover the integer weights, modular powers, finite scans and cutoffs.
"""
import argparse
import hashlib
import json
from pathlib import Path

from sandpiper import LIMIT, digits, expand, factor, table, witnesses


def weights_for(keys, edges):
    # At a prime congruent to two start at ceil(log2(p^24)).
    weights = {p: ((p**24 - 1).bit_length() if p % 3 == 2 else 1) for p in keys}
    for _ in range(100):
        changed = False
        for (p, e), fs in edges.items():
            need = sum(v * weights.get(q, 0) for q, v in fs.items()) // e + 1
            if weights[p] < need:
                weights[p] = need
                changed = True
        if not changed:
            return weights
    raise ValueError("Weight iteration failed")


def finite(folder, keys):
    folder = Path(folder)
    folder.mkdir(parents=True, exist_ok=True)
    hashes = {}
    last = "SigmaIbisFinite"

    def emit(suffix, body, report):
        nonlocal last
        name = "SigmaIbis" + suffix
        text = f"""import {last}

namespace SigmaIbis.Trillion
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 50000

{body.strip()}

#print axioms {report}
end SigmaIbis.Trillion
"""
        (folder / (name + ".lean")).write_text(text)
        hashes[name] = hashlib.sha256(text.encode()).hexdigest()
        last = name

    ps = sorted(p for p in keys if p % 3 == 2)
    qs = sorted(q for q in keys if q % 3 == 1)
    modulus = 1
    marks = []
    for q in qs:
        e = 1
        while any(pow(p, q - 1, q**(e + 1)) == 1 for p in ps):
            e += 1
        marks.append(f"({q},{e})")
        modulus *= q**e
    data = ("def points : ListQ := [" + ",".join(marks) + "]\n"
            f"def cap : ℕ := {modulus}\n"
            "theorem support : fixed points cap = true := by decide +kernel")
    emit("Points", data, "support")

    parts = []
    total = 0
    counts = []
    for p in ps:
        start = 7 if p == 5 else 3
        def above(k):
            n = start + 2*k
            return (modulus * n)**3 <= p**(5*n)
        lo, hi = -1, 1
        while not above(hi):
            lo, hi = hi, 2*hi
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if above(mid):
                hi = mid
            else:
                lo = mid
        k = hi
        total += k
        counts.append(k)
        parts.append((f"theorem f{p} : checkPow {p} points = true := by decide +kernel\n"
                      f"theorem g{p} : sweep cap {p} {k} = true := by decide +kernel"))
    batch = 48
    for i in range(0, len(ps), batch):
        report = "g" + str(ps[min(i + batch, len(ps)) - 1])
        emit(f"V{i//batch:02d}", "\n".join(parts[i:i + batch]), report)
    print(len(qs), "scored primes in class one,", len(ps), "in class two,",
          total, "finite norm checks,", modulus.bit_length(), "modulus bits", flush=True)
    return hashes, dict(zip(ps, counts)), last


def cover(folder, weights, edges, counts, last):
    tree = []
    jobs = []

    def node(keys, low, high):
        if not keys:
            xs = []
            p = low
            while p**3 <= LIMIT and (high == 0 or p < high):
                xs.append(min(factor(p)))
                p += 1
            gap = f"(leaf mu points {LIMIT} {low} {high} {digits(xs)} (by decide +kernel))"
            return ".tip", gap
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
                item = f"(barred mu {p} {e} (by decide +kernel))"
            else:
                fs = expand(edges[p, e])
                item = f"(row mu {p} {e} {digits(fs)} {witnesses(fs)} (by decide +kernel))"
            terms.append(f"(push mu {LIMIT} {p} {e} (by decide +kernel) {item}")
            e += 2
        terms.append(f"(finish mu {LIMIT} {p} {e} (by decide +kernel))" + ")" * len(terms))
        body = "\n    ".join(terms)
        val = weights[p]
        if p % 3 == 1:
            inf = f"(skipped mu points {p} {val} (by decide +kernel))"
        else:
            inf = (f"(extend mu points cap {p} {val} {counts[p]} (by decide +kernel)"
                   f" support f{p} g{p})")
        rows.append(f"theorem cover{p} : Covers mu points {LIMIT} {low} {high} t{p} :=\n"
                    f"  branch mu points {LIMIT} {low} {high} {p} {val} (by decide +kernel)\n"
                    f"    {inf}\n    {body}\n    {left} {right}")
    hashes = {}

    def emit(suffix, imports, body, report):
        name = "SigmaIbis" + suffix
        text = "\n".join("import " + mod for mod in imports) + f"""

namespace SigmaIbis.Trillion
open SigmaSandpiper (Table head empty barred row push finish)
open SigmaSandpiper.Trillion
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

{body.strip()}

#print axioms {report}
end SigmaIbis.Trillion
"""
        (Path(folder) / (name + ".lean")).write_text(text)
        hashes[name] = hashlib.sha256(text.encode()).hexdigest()
        return name

    previous = emit("Data", ["SigmaIbisTable", "SigmaSandpiperP16", "SigmaIbisPoints"],
                    "\n".join(tree), "mu")
    batch = 128
    vnames = {p: "SigmaIbisV%02d" % (j // 48) for j, p in enumerate(sorted(counts))}
    for i in range(0, len(rows), batch):
        part = rows[i:i + batch]
        uses = [vnames[p] for p, *_ in jobs[i:i + batch] if p in vnames]
        imports = [previous] + ([max(uses)] if uses else [])
        previous = emit(f"C{i//batch:02d}", imports, "\n".join(part), part[-1].split()[1])
    final = f"theorem verified : Complete {LIMIT} mu := root {LIMIT} points {top} (by decide +kernel) {cert}"
    emit("TrillionAll", [previous, last], final, "verified")
    print(len(weights), "keys,", len(edges), "finite factorizations", flush=True)
    return hashes


def generate(folder):
    keys, edges = table()
    weights = weights_for(keys, edges)
    hashes, counts, last = finite(folder, weights)
    hashes.update(cover(folder, weights, edges, counts, last))
    expected = json.loads(Path(__file__).with_name("ibis-certs.json").read_text())
    if hashes != expected:
        bad = [n for n in set(hashes) | set(expected) if expected.get(n) != hashes.get(n)]
        raise ValueError("Source mismatch in " + ", ".join(sorted(bad)))
    print(len(hashes), "generated source hashes matched", flush=True)
    return hashes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    generate(parser.parse_args().folder)
