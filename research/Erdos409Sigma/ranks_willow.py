"""Reconstruct the rank constant. Lean verifies the inequalities without this script."""

from itertools import product
from pathlib import Path
import re


P = 5
SIZE = P**6
RESET = P**5 - 1


def evaluate(poly, z):
    return sum(a * z**i for i, a in enumerate(poly)) % P


def code(values, derivative):
    return sum(v * P**i for i, v in enumerate(values)) + P**5 * (derivative % P)


def transitions():
    for u, v, w in product(range(1, P), range(P), range(P)):
        flat = (v, w) == (0, 0)
        q = [evaluate((u, v, w), z) for z in range(P)]
        for a, b, c, d in product(range(P), repeat=4):
            if (w and (c or d)) or (flat and not (c or d)):
                continue
            if not (a or b or c or d):
                continue
            s = int(bool(a))
            h = [evaluate((a, b, c, d), z) for z in range(P)]
            x = [(m * r**2) % P for m, r in zip(h, q)]
            y = [((m + s) * (r**2 + r + 1) - s) % P for m, r in zip(h, q)]
            dx = b * u**2 + 2 * a * u * v
            dy = b * (u**2 + u + 1) + (a + s) * (2 * u * v + v)
            yield code(x, dx), code(y, dy), flat, int(not s or x[0] != y[0])


def calculate(edges):
    # Row 1 indicates that the preceding base was constant.
    weights = [[0] * SIZE for _ in range(2)]
    for rounds in range(1, 51):
        updated = [[0] * SIZE for _ in range(2)]
        for i, j, flat, cost in edges:
            successor = 6 if j == RESET else weights[flat][j]
            required = max(1, cost + successor)
            updated[0][i] = max(updated[0][i], required)
            if not flat:
                updated[1][i] = max(updated[1][i], required)
        if updated == weights:
            return weights, rounds
        weights = updated
    raise RuntimeError("The finite iteration did not stabilize.")


def main():
    edges = list(transitions())
    assert len(edges) == 14304
    weights, rounds = calculate(edges)
    packed = bytes(x + 16 * y for x, y in zip(*weights))
    source = Path(__file__).with_name("SigmaWillowPaper.lean").read_text()
    match = re.search(r"^def ranks : ℕ := 0x([0-9a-f]+)$", source, re.M)
    assert match and int(match[1], 16) == int.from_bytes(packed, "little")
    caps = [max(weights[0][a::P]) for a in range(P)]
    assert caps == [3, 7, 8, 8, 6]
    print(f"Matched {len(edges)} rows in {rounds} rounds. Caps {caps}.")


if __name__ == "__main__":
    main()
