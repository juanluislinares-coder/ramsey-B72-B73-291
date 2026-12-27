#!/usr/bin/env python3
"""Independent check that R(B_72, B_73) >= 291. No dependencies.

Reads the two residue lists from the text files next to this script, builds the
red/blue colouring of K_290 and counts the pages at all 41,905 edges with bit masks
of the full neighbourhoods. It also rebuilds the page census from the 72 slack values u(d).
Exit code 0 if the colouring has no red B_72 and no blue B_73, 1 otherwise."""
import pathlib
import sys
from collections import Counter

M, SIZE_A, SIZE_B, RED_MAX, BLUE_MAX = 145, 72, 72, 71, 72


def read(path, label, size):
    tokens = pathlib.Path(path).read_text().split()
    if tokens and tokens[0] == label:
        tokens = tokens[1:]
    values = [int(t) for t in tokens]
    if len(values) != size or len(set(values)) != size or not all(0 <= v < M for v in values):
        raise SystemExit(f"INVALID: list {label} is not a set of {size} residues modulo {M}")
    return set(values)


def main():
    here = pathlib.Path(__file__).resolve().parent
    a_file = sys.argv[1] if len(sys.argv) > 1 else here / "A_R3411929_m145.txt"
    b_file = sys.argv[2] if len(sys.argv) > 2 else here / "B_CERO_290.txt"
    a, b = read(a_file, "A", SIZE_A), read(b_file, "B", SIZE_B)
    if 0 in a or any((-x) % M not in a for x in a):
        raise SystemExit("INVALID: A must omit 0 and satisfy A = -A")

    # vertex X_i is i, vertex Y_i is M + i
    def red(p, q):
        (x, u), (y, v) = (p % M, p // M), (q % M, q // M)
        if u == v:
            return ((y - x) % M in a) == (u == 0)
        return ((y - x) if u == 0 else (x - y)) % M in b

    n = 2 * M
    red_mask, blue_mask = [0] * n, [0] * n
    for p in range(n):
        for q in range(n):
            if p != q:
                (red_mask if red(p, q) else blue_mask)[p] |= 1 << q
    assert all((red_mask[p] >> q & 1) == (red_mask[q] >> p & 1) for p in range(n) for q in range(n))
    pages = {"red": Counter(), "blue": Counter()}
    for p in range(n):
        for q in range(p + 1, n):
            if red_mask[p] >> q & 1:
                pages["red"][(red_mask[p] & red_mask[q]).bit_count()] += 1
            else:
                pages["blue"][(blue_mask[p] & blue_mask[q]).bit_count()] += 1

    slack = [72 - (d in a) - sum((x + d) % M in a for x in a) - sum((x + d) % M in b for x in b)
             for d in range(1, (M + 1) // 2)]
    # each distance d gives 145 edges in every block; cross edges always sit at the limit
    red_from_u, blue_from_u = Counter({RED_MAX: M * SIZE_B}), Counter({BLUE_MAX: M * (M - SIZE_B)})
    for u in slack:
        red_from_u[RED_MAX - u] += M
        blue_from_u[BLUE_MAX - u] += M
    agree = red_from_u == pages["red"] and blue_from_u == pages["blue"]

    for colour in ("red", "blue"):
        c = pages[colour]
        print(f"{colour:4} edges {sum(c.values()):6,}  largest book {max(c)}  census {dict(sorted(c.items()))}")
    print("slack values u(d):", dict(sorted(Counter(slack).items())), " sum", sum(slack), " both counts agree:", agree)
    ok = max(pages["red"]) <= RED_MAX and max(pages["blue"]) <= BLUE_MAX and min(slack) >= 0 and agree
    print("VALID: no red B_72 and no blue B_73 on 290 vertices, so R(B_72, B_73) >= 291" if ok else "INVALID")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
