# Effective Irrationality Measure for $\Gamma(1/4)$ (`C_7b <= 676,192,086,804,691,384,797`)

This Lean `v4.37.0-rc1` (`Mathlib v4.37.0-rc1`) formalization establishes the unconditional, table-free effective irrationality upper bound

$$\mu\bigl(\Gamma(1/4)\bigr) \le 676{,}192{,}086{,}804{,}691{,}384{,}797 < 6.762 \times 10^{20}$$

for $\Gamma(1/4)$ (constant `7b` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/7b.html)), verified using only standard axioms (`propext`, `Quot.sound`, `Classical.choice`) without `native_decide`.

## Comparison with Prior Literature

Constant `7b` tracks effective upper bounds on the irrationality exponent $\mu(\Gamma(1/4))$ and explicit logarithmic-height inequalities $|\Gamma(1/4) - p/q| > \exp(-J h)$ for $h = \log\max(|p|, q)$:

- **Bruiltet (2002)** (`[Bru2002]`, [doi:10.4064/aa104-3-3](https://doi.org/10.4064/aa104-3-3)): global irrationality exponent $\mu(\Gamma(1/4)) \le 10^{143}$, with explicit inequality for $h \ge 10^{75}$.
- **Niedbala Giraudin (2026)** (`[Gir2026]`, [arXiv:2611.01711](https://arxiv.org/abs/2611.01711)): global exponent $\mu(\Gamma(1/4)) \le 3.24 \times 10^{26}$, with explicit inequality for $h \ge 5.4 \times 10^{7}$.
- **Basu (2026)** (`[Bas2026]`, [doi:10.5281/zenodo.24656894](https://doi.org/10.5281/zenodo.24656894), [`prajaybasu/gamma-measure`](https://github.com/prajaybasu/gamma-measure/tree/8ffad0435afe6242861db27f26575a1fe916c532), `PALOMAR-2026-11-29-000123 v1`; an asterisk `*` marks an unrefereed candidate entry on `teorth/optimizationproblems`):
  - Theorem 2 (table-free Lean 4 formalization): $\mu(\Gamma(1/4)) \le 909{,}688{,}988{,}913{,}294{,}915{,}201 < 9.10 \times 10^{20}$, with explicit inequality for $h \ge 10^{6}$;
  - Theorem 1 (454-cell square-lattice table candidate): $\mu(\Gamma(1/4)) \le 701{,}934{,}971{,}139{,}715{,}373{,}915^* < 7.02 \times 10^{20}$, with explicit inequality for $h \ge 10^{6}$.

The present formalization proves the unconditional, table-free global exponent bound $\mu(\Gamma(1/4)) \le J = 676{,}192{,}086{,}804{,}691{,}384{,}797 < 6.762 \times 10^{20}$, and additionally establishes the explicit inequality $|\Gamma(1/4) - p/q| > \exp(-J h)$ for all $h \ge 10^{6}$, strictly improving both Theorem 2 and Theorem 1 of `[Bas2026]`.

## Proof Architecture & Provenance

This repository imports the unmodified analytic core of [`prajaybasu/gamma-measure`](https://github.com/prajaybasu/gamma-measure/tree/8ffad0435afe6242861db27f26575a1fe916c532) (`PALOMAR-2026-11-29-000123 v1`, commit `8ffad0435afe6242861db27f26575a1fe916c532`) via a pinned Lake dependency—reusing its complex-multiplication elliptic-period setup, canonical-product growth estimates, Diaz $s = 3$ root separation (`diazAt_all`), Rosser–Schoenfeld prime estimates (whose upstream Lean proof establishes the Chebyshev bound through $500{,}000$ via generated kernel-checked witness blocks before extending by a factorial recurrence), `BoxFamily` scalar interval framework, and `separation_from_period_pair_all` / `concrete_conversion` bridge without modification. Here "table-free" refers specifically to replacing Basu's 454-cell degree-indexed clipped-disk table with a single uniform clipped-disk law in `GammaQuarter676.lean`.

All new content resides in `GammaQuarter676.lean` (`namespace GammaMeasure.Quarter676`), which replaces the single closed-form square-lattice (`hex = false`) clipped-disk uniform law with retuned parameters and proves all resulting geometry and budget margins directly in Lean:

1. **Clipped-Disk Geometry (`innerClip676`, `outerClip676`, `innerHeight676`, `outerHeight676`, `scaled_geometry676`)**:
   Uses square-lattice parameters `M_c = 30`, `W_c = 38`, `T_MIN = 60`, inner radius $19 + (1/2 - \mathrm{padding})/60$, outer radius $19 + (51/100 + \mathrm{padding})/60$, and inner height $15 \cdot \mathrm{latticeSpacing}$ to bound column counts and second moments uniformly for all scale parameters $t \ge 60$.
2. **Degree-Normalized Budget & Margin Verification (`normalized676_slacks`, `realize676`, `uniform_margins676`)**:
   Instantiates the retuned uniform law with `l10 = 37`, `r10 = 18`, `beta = 52`, `T = 9`, `T_MIN = 60`, degree cap `degreeCap676 = 58,000,000,000`, slope factor `slopeFactor676 = 14171`, and `slopeCap676 = 3,412,929,469`. Proves all degree-normalized Hermite-interpolation and zero-estimate margins across $1 \le d \le 5.8 \times 10^{10}$.
3. **Effective Separation & Mathlib-Only Main Theorem (`pair676`, `quarter_effective_table_free_676`, `quarter_exponent_table_free_676`, `quarter_main_676`, `Gamma676Solution.lean`)**:
   Feeds `degreeCap676 = 58,000,000,000`, `slopeCap676 = 3,412,929,469`, `U = 3,412,963,599`, and `m = 35,031,503,171` into `separation_from_period_pair_all` and `concrete_conversion` to establish `GammaQuarter676.main` in `Gamma676Challenge.lean` using only Mathlib vocabulary (`Real.Gamma (1 / 4)`):
   - Eventual denominator bound: for every $\nu > J$, $|\Gamma(1/4) - p/q| \ge q^{-\nu}$ for all sufficiently large $q$;
   - Supremum irrationality exponent bound: $\mu(\Gamma(1/4)) \le J$;
   - Effective logarithmic-height bound: $|\Gamma(1/4) - p/q| > \exp(-J h)$ whenever $h = \log \max(|p|, q) \ge 10^6$.

### Arithmetic and Tactics

All interval, polynomial, and budget inequalities in `GammaQuarter676.lean` are discharged inside Lean `v4.37.0-rc1` using `decide +kernel`, `decide`, `norm_num`, `ring`, `positivity`, `linarith`, `nlinarith`, `omega`, `field_simp`, and `simp` over the `Scalar` interval framework of `prajaybasu/gamma-measure`, with zero `sorry` outside `Gamma676Challenge.lean` and zero `native_decide`.

## Scope & Limitations

- The proved theorem `GammaQuarter676.main` improves the unconditional upper bound for $\Gamma(1/4)$ only (not $\Gamma(1/3)$) and holds for logarithmic height $h \ge 10^6$ (yielding the eventual and $\sup$-exponent bounds unconditionally).
- It does not determine the exact irrationality measure of $\Gamma(1/4)$ (conjectured to be $2$).
- Offline search for the retuned scalar parameters lies outside Lean; every geometric, analytic, and rational inequality entering the proof is verified inside Lean `v4.37.0-rc1` under standard axioms only.

## Building

```bash
lake build
```

## Automation & AI Assistance

Offline numerical search identified the retuned square-lattice clipped-disk parameters ($M_c = 30$, $W_c = 38$, $T_{\min} = 60$) and degree-uniform margins (outside the trusted base; every inequality is verified inside Lean `v4.37.0-rc1`). AI assistance drafted and structured `GammaQuarter676.lean` and `Gamma676Solution.lean` over the pinned upstream core; see `formalization.yaml` for structured automation metadata.

---

## License

This work is licensed under the [MIT License](../LICENSE); see [NOTICE](NOTICE) for attribution to `prajaybasu/gamma-measure` and its upstream dependencies.
