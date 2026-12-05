# Pure-Kernel `Lean 4` Formalization and Exact 128-Bit Integer Farkas Certificates for Cap Sets in $\mathrm{AG}(n, 3)$

[![Preprint DOI](https://img.shields.io/badge/Preprint%20DOI-10.5281%2Fzenodo.24850387-blue)](https://doi.org/10.5281/zenodo.24850387)
[![Software DOI](https://img.shields.io/badge/Software%20DOI-10.5281%2Fzenodo.24850402-blue)](https://doi.org/10.5281/zenodo.24850402)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

Companion `Lean 4` formalization, barrier interior-point GPU column-generation solver, exact 128-bit integer Farkas certificate archive (`cap_set_farkas_certificates.txt`), and standalone zero-floating-point C++17 / Python verifiers for:

> **Katsutoshi Hashimoto**, *A Recursive Codimension-2 Affine-Plane Flag Hierarchy and Exact Integer Farkas Certificates for Cap Sets in $\mathrm{AG}(n, 3)$*, December 2026.  
> Preprint DOI: [`10.5281/zenodo.24850387`](https://doi.org/10.5281/zenodo.24850387) | Software & Certificates DOI: [`10.5281/zenodo.24850402`](https://doi.org/10.5281/zenodo.24850402)

---

## Highlights & Summary of Certified Results

Let $r(n)$ denote the maximum size of a cap set (a subset containing no non-trivial three-term arithmetic progression) in $\mathbb{F}_3^n = \mathrm{AG}(n, 3)$.

### 1. Pure-Kernel `Lean 4` Formalization (`CapSetFlag/`, `0 sorry`, `0 native_decide`)
All **7 modules** (`3,616` lines, `253` declarations, `44` top-level audited theorems) compile in `Lean 4 v4.35.0` + `Mathlib v4.35.0` using **standard foundational axioms `[propext, Classical.choice, Quot.sound]` only** (`0 sorryAx`, `0 Lean.ofReduceBool`):

| Dimension $n$ | Best Known LB | Prior `Lean 4` UB (`Leaps in Bounds`) | **Present Pure-Kernel `Lean 4` UB** | Kernel Theorem |
| :-: | :-: | :-: | :-: | :--- |
| $1$ | $2$ | $2$ | **$2$** (Exact) | `CapSetFlag.upperBound_1` |
| $2$ | $4$ | $4$ | **$4$** (Exact) | `CapSetFlag.upperBound_2` |
| $3$ | $9$ | $9$ | **$9$** (Exact) | `CapSetFlag.upperBound_3` |
| $4$ | $20$ | $20$ | **$20$** (Exact) | `CapSetFlag.upperBound_4` |
| **$5$** | $45$ | $162$ | **`45` (Exact)** | `CapSetFlag.upperBound_5` |
| **$6$** | $112$ | $486$ | **`114`** | `CapSetFlag.upperBound_6_1step` |
| **$7$** | $236$ | $1,458$ | **`296`** | `CapSetFlag.upperBound_7_uncond_1step` |
| **$8$** | $512$ | $4,374$ | **`783`** | `CapSetFlag.upperBound_8_uncond_1step` |

Definitions `CapSetFlag.IsCap`, `CapSetFlag.LowerBound`, and `CapSetFlag.UpperBound` match `LeapsInBounds.CapSet` definitionally (`Iff.rfl`). In addition, `HighDim1Step.lean` proves pure-kernel conditional propagation `r(7) <= 286 -> r(8) <= 759 -> r(9) <= 2,041 -> r(10) <= 5,548`.

### 2. Exact 128-Bit Integer Farkas Certificates (`6 <= n <= 10`, Zero Floating-Point Operations)

| $n$ | Best Known LB | Prior Best UB | **Present Certified UB** | Refuted $m$ | Valid $3 \times 3$ Grids | Strict Integer Margin |
| :-: | :-: | :--- | :-: | :-: | :-: | :-: |
| **$6$** | $112$ | $112$ (Potechin 2008) | **$112$** (+ unique spectrum $\{(22,45,45),(36,36,40)\}$) | $113$ | $2,389,886$ | $+19,697,998,425$ |
| **$7$** | $236$ | $291$ (Versluis 2017) / $288^*$ (Thackeray 2022) | **`286`** | $287$ | $1,458,139,146$ | $+1,774,583,444,062$ |
| **$8$** | $512$ | $771$ (Versluis 2017) | **`759`** | $760$ | $0$ (level-1 / `Lean 4`) | $+245,916,000$ |
| **$9$** | $1,082$ | $2,070$ (Versluis 2017) | **`2,041`** | $2,042$ | $0$ (level-1 / `Lean 4`) | $+3,193,496,280$ |
| **$10$** | $2,432$ | $5,619$ (Versluis 2017) | **`5,548`** | $5,549$ | $0$ (level-1 / `Lean 4`) | $+93,666,669,948$ |

---

## Replication Instructions

### A. Build & Audit the Pure-Kernel `Lean 4` Formalization
```bash
lake exe cache get
lake build
lake env lean scripts/verify_axioms.lean
```

### B. Verify All 128-Bit Integer Farkas Certificates (Zero Floating-Point Arithmetic)
1. **Standalone C++17 OpenMP Verifier** (verifies $100\%$ of 1-step and 2-step certificates through $n = 10$, including the full $1.458 \times 10^9$-grid sweep at $n = 7$, with zero external dependencies and zero IEEE-754 floating-point types):
   ```bash
   g++ -O3 -std=c++17 -fopenmp verify_certificates.cpp -o verify_certificates
   ./verify_certificates cap_set_farkas_certificates.txt
   ```
2. **Standalone Pure-Python Arbitrary-Precision `int` Verifier** (verifies $\mathcal{F}_4$, all 1-step certificates, pencil-list completeness, dual row constructions for $5 \le n \le 10$, and $100\%$ of CPU grid sweeps through $n = 6$; pass `--all-dims` for single-core $n = 7$ sweep):
   ```bash
   python verify_certificates_standalone.py
   ```

---

## Author & License
- **Author**: Katsutoshi Hashimoto (Independent Researcher, Kyoto, Japan) — ORCID: [`0009-0009-8292-5085`](https://orcid.org/0009-0009-8292-5085)
- **License**: MIT License (see [`LICENSE`](LICENSE))
