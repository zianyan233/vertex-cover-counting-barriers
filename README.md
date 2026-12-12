# Exact Recurrences and Structural Barriers for Counting Labeled Graphs with Vertex Cover ≤ k

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25120747.svg)](https://doi.org/10.5281/zenodo.25120747)

**Author:** Yuanhongde Wang (ORCID: [0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481))

Formalized algorithmic bounds, exact recurrences, and structural/LP barriers for the open problem posed by Daniel Lokshtanov at **Dagstuhl Seminar 25041** (*Solving Problems on Graphs: From Structure to Algorithms*, Section 4.4, *Dagstuhl Reports*, Vol. 15, Issue 1, p. 105, 2025; DOI `10.4230/DagRep.15.1.105`): computing the number $f(n, k)$ of labeled $n$-vertex simple graphs with vertex cover size at most $k$ in $2^{o(n^2)}$ time uniformly over all $k \le n$.

> **Status:** The uniform $2^{o(n^2)}$ scalar counting problem remains **open** in the $k = \Theta(n)$ worst-case regime. This repository formalizes exact recurrences achieving $2^{o(n^2)}$ for $k = o(n)$, a polynomial-time diagonal correction at $n = 2k$, a sharpened $2^{\binom{n}{2} - (n-k)^2 + O(n^{3/2}\log(n+2))}$ exact algorithm in the interior $n \le 2k$, and machine-checked barriers ruling out fixed binary edge layouts, isomorphism-compressed inclusion-exclusion enumeration, and naive Nemhauser–Trotter half-integral LP kernel reductions.

## Summary of Lean 4 Formalization (2,406 Lines, 0 `sorry`, Standard Axioms Only)

| File | Lines | Scope |
| :--- | :---: | :--- |
| [`lean/Counting.lean`](lean/Counting.lean) | 756 | Exact $n > 2k$ recurrence, `VC.exchange`, `VC.algorithm_correct` ($2^{o(n^2)}$ for $k = o(n)$) |
| [`lean/Barrier.lean`](lean/Barrier.lean) | 343 | Rank/layout obstructions (`Barrier.zeta_cost`, `Barrier.layout_bound`, `Barrier.orbit_bound`) |
| [`lean/Diagonal.lean`](lean/Diagonal.lean) | 286 | Exact polynomial-time diagonal correction at $n = 2k$ (`VC.Wave.diagonal_correct`) |
| [`lean/Bipartite.lean`](lean/Bipartite.lean) | 257 | Bipartite Euler / convolution identities (`VC.Wave.bip_correct`, `VC.Wave.convolution`) |
| [`lean/Kernel.lean`](lean/Kernel.lean) | 203 | Nemhauser–Trotter all-half LP kernel obstruction (`VC.Wave.Slots.unique_half`) |
| [`lean/Active.lean`](lean/Active.lean) | 181 | Strict interior pruned recurrence (`VC.Wave.interior_correct`, `VC.Wave.main_correct`) |
| [`lean/Scalar.lean`](lean/Scalar.lean) | 152 | Scalar step identities (`VC.Wave.scalar_step`) |
| [`lean/Packing.lean`](lean/Packing.lean) | 126 | Packing and growth-step bounds (`VC.Wave.packing_bound`, `VC.Wave.growth_step`) |
| [`lean/Enumeration.lean`](lean/Enumeration.lean) | 102 | Inclusion-exclusion union enumeration bounds (`Enumeration.group_prefixes`) |

Detailed write-up: [`WAVE2_RESULT.md`](WAVE2_RESULT.md). Exact verification scripts: [`scripts/`](scripts/) (exhaustively matched against all $2^{\binom{n}{2}}$ labeled graphs through $n = 7$, independent extensions through $n = 10$, and recurrences through $n = 12$, plus exact $n = 40$ diagonal correction).

## License

MIT License. See [`LICENSE`](LICENSE).
