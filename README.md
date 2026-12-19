# Non-Submodular Query Pricing in Arithmetic Tensor Geometry: Exact Cutoffs and Quadratic Vanishing

**Guicong Li**

[**Paper PDF**](paper/main.pdf) · **arXiv** *(forthcoming, `cs.IT` / `math.IT`)* · **Lean `4.34.0` + Mathlib** · [**485 Verified Declarations (`0 sorry`)**](verification.txt) · [**MIT License**](LICENSE)

---

This repository accompanies the preprint *Non-Submodular Query Pricing in Arithmetic Tensor Geometry: Exact Cutoffs and Quadratic Vanishing*. It contains the complete LaTeX source and compiled PDF ([`paper/`](paper)), the full **55-module / 485-declaration Lean 4 formalization**, the automated axiom-audit runner ([`check.py`](check.py), transcript in [`verification.txt`](verification.txt)), and the exact arbitrary-precision rational companion calculator ([`price_bounds.py`](price_bounds.py), [`test_price.py`](test_price.py)).

In classical information theory, conditioning cannot raise entropy ($H(X \mid Z, A) \le H(X \mid Z)$), and the same decreasing-marginal law governs linear rank, matroid rank, and all nonnegative mixtures thereof. We determine the exact minimax classical approximation distance and realizability boundary for non-submodular three-item partial-bridge bills, and prove exact cutoffs, two-regime scaling, and quadratic vanishing inside OpenAI's simultaneous adelic comparison (SAC) framework for arithmetic tensor geometry.

---

## Paper-to-Lean Master Index

Every theorem and proposition in the paper is mapped below to its machine-checked Lean 4 declarations (full 105-declaration index in Appendix Table A.1 of [`paper/main.pdf`](paper/main.pdf)):

| Paper Result | Statement Summary | Key Lean 4 Modules & Declarations | Assumptions |
|---|---|---|---|
| **Lemma 2.2 & Prop. 2.3** | Classical submodular / Shannon entropy / linear & matroid rank exclusion | [`PartialBill.lean`](PartialBill.lean) (`partial_pair_lower`), [`ClassicalPrices.lean`](ClassicalPrices.lean) (`shannon_falls`, `linear_falls`, `rank_falls`), [`Marginal.lean`](Marginal.lean) (`mix_falls`) | **Unconditional** |
| **Theorem 2.4** | Exact minimax classical distance ($\Delta/4$ on 8 bills, $\Delta/2$ on 2-quote & 12 marginals), quantitative outside-feasibility gap ($L/2$, $L$), explicit 4-source finite/countable entropy & rank attainment, and iff realizability/infimum characterization | [`ExactDistance.lean`](ExactDistance.lean) (`exact_distance`, `distance_characterization`), [`Distance.lean`](Distance.lean) (`outside_gap`, `approaching_iff`), [`EntropyProduct.lean`](EntropyProduct.lean) (`best_entropy`), [`RankCover.lean`](RankCover.lean) (`best_rank_mix`), [`CountableEntropy.lean`](CountableEntropy.lean) | **Unconditional** |
| **Theorem 4.2 & Prop. 4.3** | Single-gate strict rise $z/K(s) \in (\frac{1}{2}-4s^2, \frac{1}{2}-\frac{1}{5}s^2) \to \frac{1}{2}$ and exact admissible price interval | [`SingleGate.lean`](SingleGate.lean) (`single_gate_half`), [`OneInterval.lean`](OneInterval.lean) (`single_strong`, `allowed_one_jump`), [`PortDistance.lean`](PortDistance.lean) (`single_distance`) | `Narrow s`, `OneGate s` |
| **Theorem 5.5** | Four-gate repeated-variable chain exact cutoff $h_c(s) = \frac{5}{4} + \frac{16s^2-12s^4}{(1-6s^2)(1+2s^2)}$; strict rise iff $b>h$ and $h<h_c(s)$; partial bridge $(5/8, 5/4)$ | [`Critical.lean`](Critical.lean) (`critical_solves`), [`Diagonal.lean`](Diagonal.lean) (`cutoff`), [`Bridge.lean`](Bridge.lean) (`jump_iff`), [`Results.lean`](Results.lean) (`price_law`), [`PortDistance.lean`](PortDistance.lean) (`physical_exact_iff`), [`Distance.lean`](Distance.lean) (`partial_at_five_quarters`) | `Narrow s`, `Angular T`, `DigitSite` |
| **Theorem 6.4** | Two-regime scaling law $\Delta/K(s) = \Theta(\ell \min(1, x/s^2))$ ($x=(h_c(s)-h)_+$, $\ell=\min(b-h,x)$) | [`Scale.lean`](Scale.lean) (`amount_on_ports`), [`Sharpened.lean`](Sharpened.lean) (`sharp_scale`), [`Results.lean`](Results.lean) (`price_window`) | `Angular T`, `FreshInputs` / `FirstTests` (+ `VerticalMasks`) |
| **Theorem 6.5** | Quadratic vanishing at $h_c(s)$: $d_s'(h_c(s)) = 0$ with no two-sided second-order expansion | [`AtCut.lean`](AtCut.lean) (`debt_lipschitz`, `flat_at_cut`, `no_common_quadratic`) | `Narrow s`, `Angular T`, `FreshInputs` |
| **Proposition 6.7** | Inverse width criterion and $\Theta(s^6)$ normalized ($\Theta(s^9)$ unnormalized) residual at $h_1(s) = \frac{5}{4}+16s^2$ | [`Width.lean`](Width.lean) (`inverse_threshold`, `shift_second`, `sixth_power`) | `Narrow s`, `Angular T`, `FreshInputs` |
| **Proposition 6.8** | Small-width limit bracket and Benchmarks I–III (including $s = 2^{-40}, h = 5/4$ certified $>0$) | [`LimitPrice.lean`](LimitPrice.lean) (`bracket_limits`), [`Combined.lean`](Combined.lean) (`Q_SAC`), [`Payments.lean`](Payments.lean) (`actual_payment`, `grid_payment`), [`Results.lean`](Results.lean) (`AC3_interval`, `W5_resolution`), [`PortDistance.lean`](PortDistance.lean) (`Q_distance_of_order`, `AC3_distance`) | Explicit SAC interfaces (see paper Table A.1) |

---

## Trust Boundary & Axiom Audit

We explicitly separate unconditionally verified theorems from interface-parameterized ones:

1. **Unconditional core (Section 2):** Every classical exclusion, arbitrary partial-bridge lower bound, quantitative outside-feasibility separation ($L/2, L$), explicit four-source finite and countable discrete Shannon entropy realization, linear/matroid rank-mixture realization, and iff realizability/infimum characterization is proved from Lean 4 + Mathlib alone with **zero external assumptions**.
2. **Parameterized SAC interfaces (Sections 4–6):** Because OpenAI's December 14, 2026 SAC preprint (*Simultaneous Adelic Comparison and Arithmetic Tensor Geometry*) has not yet been formalized end-to-end in Lean, every SAC-dependent theorem takes the cited SAC rules as explicit typed structure parameters (documented mathematically in Section 3 of the paper). No critical threshold, gate bound, or copy-comparison inequality is assumed as an input.
3. **Standard axioms only:** [`check.py`](check.py) compiles all 55 modules sequentially with `-DwarningAsError=true` and runs `#print axioms` on every one of the **485 declarations**. As recorded in [`verification.txt`](verification.txt), there are **0 errors, 0 warnings, 0 `sorry`s, and 0 custom `axiom`s**; every declaration depends strictly on a subset of Lean's three standard foundation axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Repository Structure (7 Lean Layers + Paper)

| Layer / Path | Contents | Count |
|---|---|---:|
| **Layer 1 · Abstract & Classical** | `Marginal`, `ClassicalPrices`, `GateBounds`, `Experiments`, `FromGates` | 5 modules · 43 decls |
| **Layer 2 · Single-Gate System** | `SingleGate`, `OneInterval` | 2 modules · 23 decls |
| **Layer 3 · Ports, Terms & Legacy** | `Sectors`, `Chains`, `Ports`, `Return`, `Copies`, `Combined`, `Contacts` | 7 modules · 68 decls |
| **Layer 4 · Cutoff & Reverse Induction** | `Arc`, `Reference`, `Transfer`, `Mesh`, `Sweep`, `Endpoint`, `Critical`, `Route`, `Physical`, `Diagonal`, `Bridge` | 11 modules · 97 decls |
| **Layer 5 · Scaling & Phase Transition** | `CostCeiling`, `Power`, `Slope`, `ChainPower`, `TwoSided`, `Scale`, `Slice`, `Ray`, `EdgeRates`, `Boundary`, `Sharpened`, `AtCut`, `Width` | 13 modules · 97 decls |
| **Layer 6 · Tight Brackets & Entry** | `Guarded`, `Estimate`, `AC3Interval`, `LimitPlan`, `LimitPrice`, `Mirror`, `Angles`, `Payments`, `Results` | 9 modules · 60 decls |
| **Layer 7 · Exact Distance & Realizability** | `PartialBill`, `FiniteEntropy`, `EntropyProduct`, `RankCover`, `ExactDistance`, `PortDistance`, `CountableEntropy`, `Distance` | 8 modules · 97 decls |
| **Verification & Companion Tools** | [`lean-toolchain`](lean-toolchain), [`check.py`](check.py), [`verification.txt`](verification.txt), [`price_bounds.py`](price_bounds.py), [`test_price.py`](test_price.py) | 5 files |
| **Paper Source & PDF** | [`paper/main.tex`](paper/main.tex), `paper/sections/`, `paper/figures/`, [`paper/refs.bib`](paper/refs.bib), [`paper/main.bbl`](paper/main.bbl), [`paper/main.pdf`](paper/main.pdf) | 17 files |

---

## Verification & Reproduction

### 1. Exact Rational Companion Calculator (Python 3, stdlib only)

Evaluates all proven rational brackets with arbitrary-precision `fractions.Fraction` and outward rounding at final display:

```bash
python -B test_price.py
python -B price_bounds.py                 # Benchmark II (s = 1/128, h = 5/8, b = 21/8)
python -B price_bounds.py --single 1/16   # Single-gate rise interval
python -B price_bounds.py --w5            # 33-point grid at s = 2^-40 (Table A.2)
```

### 2. Re-verifying All 485 Lean 4 Declarations

Install `Lean 4.34.0` (see [`lean-toolchain`](lean-toolchain)) together with a precompiled `Mathlib` packages directory (tested against Mathlib commit `5ed2965256430c3649e86755f9576b54eca72435`), then set `ORGANIZATION_PACKAGES` to the folder containing the compiled `.lake/build/lib/lean` trees:

```bash
ORGANIZATION_PACKAGES=/path/to/packages python -B check.py
```

Pass `--resume` to reuse an unmodified verified prefix. The full reference audit log is checked in at [`verification.txt`](verification.txt).

### 3. Rebuilding the Paper PDF (LaTeX)

```bash
cd paper
pdflatex -interaction=nonstopmode main.tex
bibtex main
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

On Windows PowerShell, `.\build.ps1 -Clean` inside `paper/` runs the same build (set `$env:TEX_BIN` if `pdflatex` is not on `PATH`).

---

## Citation

```bibtex
@misc{Li2026NonSubmodularSAC,
  author       = {Guicong Li},
  title        = {Non-Submodular Query Pricing in Arithmetic Tensor Geometry: Exact Cutoffs and Quadratic Vanishing},
  year         = {2026},
  month        = dec,
  howpublished = {Preprint and Lean~4 formalization, \url{https://github.com/raylee3037-arch/non-submodular-query-pricing-sac}}
}
```

## License

Released under the [MIT License](LICENSE).
