# The book Ramsey number R(B_72, B_73) is 291

Juan Luis Linares O. (ORCID https://orcid.org/0009-0007-6510-8409) · 26 December 2026 · S1N

Spanish version: Ramsey290_es.pdf (source Ramsey290_es.tex) is the same note in Spanish, and LEEME.md is this page in Spanish.

B_k is the book with k pages, that is, k triangles sharing an edge. This package gives a red/blue coloring of K_290 with no red B_72 and no blue B_73. With the upper bound R(B_{n-1}, B_n) <= 4n-1 of Rousseau and Sheehan (1978) this proves R(B_72, B_73) = 291, the case n = 73. The value was known to be 290 or 291.

| File | Content |
|---|---|
| Ramsey290.pdf, Ramsey290.tex | Two-page note with the construction and a check by 72 integer inequalities |
| A_R3411929_m145.txt, B_CERO_290.txt | The two sets of residues modulo 145 (the first letter is a label) |
| verify.py | Independent check in Python, no dependencies |
| verificar.s1n | Independent exhaustive check in S1N-PROG |
| Ramsey290.lean | Lean 4 proof of both bounds |
| SHA256SUMS.txt | File hashes |

## Quick check

    python3 verify.py
    shasum -a 256 -c SHA256SUMS.txt

The program needs Python 3.10 or later and takes about a second. It builds the coloring and examines all 41,905 edges. The expected counts are 20,880 red edges with at most 71 pages and 21,025 blue edges with at most 72 pages.

## Formal proof

Ramsey290.lean imports Mathlib and contains both sets and all definitions. The verified environment used Lean 4.29.1 and Mathlib revision 5e932f97dd25535344f80f9dd8da3aab83df0fe6. From a Lean project with this Mathlib revision built, run

    lake env lean /path/to/Ramsey290.lean

To inspect the dependencies, add the following line to a working copy and rerun Lean. The expected axioms are propext, Classical.choice and Quot.sound.

    #print axioms ramsey_B72_B73_eq_291

The theorem states the two adjacent bounds directly. Some red/blue edge coloring of K_290 avoids both books, and every red/blue edge coloring of K_291 has a red edge with at least 72 red pages or a blue edge with at least 73 blue pages. In the file a coloring is a symmetric Boolean function of two vertices. The upper bound is due to Rousseau and Sheehan. The file proves it again instead of assuming it. The compiled proof was also checked with leanchecker.

## Provenance

Juan Luis Linares O. directed the work with his S1N system. AI assistance came from Claude, Gemini and OpenAI Codex. The coloring was found by a computer search on one GPU. The proof does not depend on the search.

Related cases by the same author: R(B_63, B_64) = 255 (https://doi.org/10.5281/zenodo.25422277), R(B_64, B_65) = 259 (https://doi.org/10.5281/zenodo.25432296) and R(B_67, B_68) = 271 (https://doi.org/10.5281/zenodo.25654939).

License: CC BY 4.0.
