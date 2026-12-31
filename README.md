# Heilbronn's Triangle Problem in the Unit Square (`n = 66`) — Formally Verified World Record in Lean 4

[![Lean 4.37.1](https://img.shields.io/badge/Lean-4.37.1%20pure%20kernel-blue)](lean/HeilbronnSquare66.lean)
[![Official Record PR #1040](https://img.shields.io/badge/tejstead%2Fheilbronn--site-PR%20%231040%20MERGED-brightgreen)](https://github.com/tejstead/heilbronn-site/pull/1040)
[![DOI](https://img.shields.io/badge/Zenodo%20DOI-10.5281%2Fzenodo.25832266-0077B5)](https://doi.org/10.5281/zenodo.25832266)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0005--5544--1772-A6CE39)](https://orcid.org/0009-0005-5544-1772)

**Author:** Mikołaj Kuśmierek (University of Szczecin, ORCID [`0009-0005-5544-1772`](https://orcid.org/0009-0005-5544-1772))  
**Date:** December 31, 2026  
**Official Record Table:** [`https://math.tejstead.com/heilbronn/`](https://math.tejstead.com/heilbronn/) — merged via [`tejstead/heilbronn-site#1040`](https://github.com/tejstead/heilbronn-site/pull/1040)  
**Consecutive Record Companion (`n = 65`):** [`heilbronn-square-n65-lean4`](https://github.com/kusmierekmikolaj-wq/heilbronn-square-n65-lean4) (PR #1039, Zenodo DOI [`10.5281/zenodo.25806811`](https://zenodo.org/records/25806811))

---

## Main Result

We establish a new world-record lower bound for Heilbronn's triangle problem in the unit square $[0, 1]^2$ for $n = 66$ points:

$$H(66) \ge \frac{681\,046\,655\,704\,027\,588\,373\,953\,149}{500\,000\,000\,000\,000\,000\,000\,000\,000\,000} = 0.001362093311408055176747906298$$

| Metric | Previous Record (PR #1038) | **New Record (PR #1040)** | Change |
|---|---:|---:|---:|
| Normalized minimum area $H(66)$ | `0.0013547695696997...` | **`0.001362093311408055176747906298`** | **`+0.540589%`** |
| Scaled density $n^2 H(66)$ | `5.901376` | **`5.933278`** | `+0.031902` |
| Minimal tied triangles ($\le 1+10^{-9}$) | `11` | **`126`** (`126` congruence classes) | Rigid optimum |
| Triples checked | `45,760` | **`45,760`** (`274,560` ordered) | 100% exact |
| Machine-checked formal proof | — | **Lean 4.37.1 (`by rfl`, 0 `sorry`)** | Verified (`37.29s`) |

![Heilbronn Square n=66 World Record Configuration](square_n66_figure.svg)

---

## Independent Verification

### 1. Pure-Kernel Lean 4 Proof (Zero External Dependencies)
```bash
lean lean/HeilbronnSquare66.lean
```
- **Zero `sorry`**, **zero `native_decide`**, **zero Mathlib/Lake dependencies**.
- Verifies all $\binom{66}{3} = 45\,760$ triangles (lifted via $S_3$ permutation symmetry to all $274\,560$ ordered distinct triples of `Fin 66`) purely inside the Lean 4 kernel (`by rfl`, ~37s).
- `#print axioms` output:
  ```text
  'HeilbronnSquare66.heilbronn_square_66_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'HeilbronnSquare66.bound_fraction_exact' does not depend on any axioms
  'HeilbronnSquare66.strictly_beats_previous_record' does not depend on any axioms
  ```

### 2. Zero-Dependency Exact Rational Python Verifier
```bash
python3 verify_independent_n66.py data/square-n66/coordinates.txt
```
Uses only Python's standard library (`fractions.Fraction`, `math.lcm`) — zero floating-point arithmetic in feasibility or area comparisons.

---

## Repository Contents

- `lean/HeilbronnSquare66.lean` — standalone pure-kernel Lean 4.37.1 formal proof
- `data/square-n66/coordinates.txt` — exact 15-decimal coordinates ($D = 10^{15}$)
- `data/square-n66/meta.json` — submission metadata merged in `tejstead/heilbronn-site#1040`
- `verify_independent_n66.py` — standalone exact rational verifier (stdlib Python 3)
- `paper/Heilbronn_Square_n66_Lean4_Preprint.pdf` — 3-page preprint PDF
- `square_n66_figure.svg` — vector visualization of all 66 points and 126 minimal triangles

## License

MIT License (code and Lean 4 formalization); CC BY 4.0 (preprint paper and figures).
