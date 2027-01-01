# The Exact Configuration-LP Integrality Gap of Two for $(1,\varepsilon)$- and Single-Band Restricted Max-Min Fair Allocation

[![Hexagon](https://img.shields.io/badge/Hexagon-2701.00489v1-2563eb)](https://hexagonmath.org/2701.00489)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25865106.svg)](https://doi.org/10.5281/zenodo.25865106)

Preprint, pure-kernel Lean 4.36.0 + Mathlib formalization, and standalone exact-arithmetic verifier by Jing Qian (`ORCID: 0009-0009-2961-3648`).

## Headline Results

Using a weighted cochain inequality on the **slot-matching complex** of whole LP configurations (bypassing the minimal-bundle conflict graph and edge-explosion analyses), we prove:

1. **Single-Band Exact Gap Two (`santa_claus_single_band_gap_two`)**: Whenever $\mathrm{CLP}(T)$ is feasible ($T > 0$) and every thin item ($0 < a_i < T/2$) lies in a single reciprocal band $[T/(2r),\, T/(2(r-1)))$ for some integer $r \ge 2$---with arbitrary fat values and arbitrary player--item incidences---there is an integral allocation of minimum value at least $T/2$ (sharp in every band $r \ge 2$, formalized in `santa_claus_gap_two_sharp`).
2. **Exact Gap Two for $(1,\varepsilon)$- and Two-Value Instances (`santa_claus_two_value_gap_two`)**: Every finite restricted Santa Claus instance whose positive item values take at most two distinct values satisfies $T^* \le 2\,\mathrm{OPT}$, matching the lower bound $2$ and improving Chan--Tang--Wu ($3$) and Haxell--Szabó ($< 3$ / $\lim_{\varepsilon\to 0} < 2.479$).
3. **Resolution of Haxell--Szabó's $(1,1/3)$ Question (`santa_claus_one_third_two_thirds`)**: Every $(1, 1/3)$-restricted instance with feasible $\mathrm{CLP}(1)$ satisfies $\mathrm{OPT} \ge 2/3$ (sharp gap $3/2$).
4. **Bounded Thin Spread & Adjacent Bands (`santa_claus_bounded_spread`, `santa_claus_adjacent_bands`)**: Thin spread $\kappa \in [1, 2)$ yields $\mathrm{Gap} \le 1 + \kappa < 3$; adjacent bands $[1/(r+1), 1/(r-1))$ ($r \ge 3$) yield $\mathrm{Gap} \le 2 + 1/(r-1)$.
5. **Additional Machine-Checked Bounds**: Matching-complex weighted cochain connectivity (`matching_complex_quota_bound_weighted`, `matching_complex_quota_bound`), no-fat sorted-slot gap $2$ (`santa_claus_no_fat_gap_two`), disjoint multi-band cores (`santa_claus_disjoint_multi_band_gap_two`), and Selector Lemma / half-integral / two-configuration gap $2$ (`santa_claus_selector_lemma`, `santa_claus_half_integral_gap_two`, `santa_claus_two_config_gap_two`).

## Verification

### Pure-Kernel Lean 4.36.0 + Mathlib (`lean4/`)

19 `.lean` files (`2,668` lines total), zero `sorry` / `admit` / custom `axiom` / `native_decide` / `unsafe` / `partial` / `set_option`. All 92 public declarations (including all 13 exported theorems in `SantaClausGap2/MainTheorem.lean`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.

```bash
cd lean4
lake exe cache get
./verify_lean.sh
```

`verify_lean.sh` runs the forbidden-construct scan, `lake --wfail build`, `#print axioms` verification across all 92 declarations, and independent kernel replay via `lake env leanchecker --fresh SantaClausGap2.MainTheorem`.

### Standalone Zero-Float Example Verifier (`paper/verify_examples.py`)

```bash
cd paper
python3 -B verify_examples.py
```

Checks the sharp $d$-cluster family ($d = 2, \dots, 24$), the $d = 3$ $(1, 1/3)$ sharpness instance, the sharp $7/9$ local obstruction on $(2,1,1,1)$, the $4$-player $2\times 2$ instance, and the $21$-player Fano $14 > 12$ count using only Python standard-library integers and `fractions.Fraction`.

## Repository Layout

- `paper/`: 14-page LaTeX manuscript (`main.tex`, `main.bbl`, `refs.bib`, `main.pdf`) and exact verifier (`verify_examples.py`, `verify_examples.log`).
- `lean4/`: Complete Lean 4.36.0 + Mathlib library (`SantaClausGap2.lean`, `SantaClausGap2/*.lean`, `verify_lean.sh`).

## License & Provenance

Code and formalization are licensed under the MIT License (`LICENSE`); the manuscript text is CC BY 4.0. Large language models assisted with proof exploration, adversarial auditing, Lean 4 formalization, and editing under the author's direction; all main results are machine-checked end to end in Lean 4's pure kernel.
