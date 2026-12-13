# Effective Irrationality Measure for $\Gamma(1/4)$ (`C_7b <= 676,192,086,804,691,384,797`)

Lean `v4.37.0-rc1` (`Mathlib v4.37.0-rc1`) formalization establishing the unconditional, table-free effective irrationality upper bound

$$\mu\bigl(\Gamma(1/4)\bigr) \le 676{,}192{,}086{,}804{,}691{,}384{,}797 < 6.762 \times 10^{20}$$

for $\Gamma(1/4)$ (constant `7b` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/7b.html)), together with the explicit inequality $|\Gamma(1/4) - p/q| > \exp(-J h)$ for logarithmic height $h = \log \max(|p|, q) \ge 10^6$, verified using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

This formalization adapts the table-free clipped-disk uniform law of Prajay Basu (2026, `[Bas2026]`, [doi:10.5281/zenodo.24656894](https://doi.org/10.5281/zenodo.24656894), [`prajaybasu/gamma-measure`](https://github.com/prajaybasu/gamma-measure/tree/8ffad0435afe6242861db27f26575a1fe916c532), `PALOMAR-2026-11-29-000123 v1`), importing its unmodified analytic core as a pinned Lake dependency and proving a retuned single closed-form disk law in `GammaQuarter676.lean` that improves both Basu's table-free bound $909{,}688{,}988{,}913{,}294{,}915{,}201$ ($< 9.10 \times 10^{20}$, Theorem 2) and 454-cell table-based bound $701{,}934{,}971{,}139{,}715{,}373{,}915^*$ ($< 7.02 \times 10^{20}$, Theorem 1).

## Repository Layout

- `upper-bound-lean/` — Complete Lean `v4.37.0-rc1` formalization (`Gamma676Challenge.lean`, `GammaQuarter676.lean`, `Gamma676Solution.lean`, `AxiomAudit.lean`, `formalization.yaml`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `SHA256SUMS.txt`, `README.md`, `NOTICE`).
- `LICENSE` — MIT License.
- `NOTICE` — Upstream attribution for `prajaybasu/gamma-measure` and its upstream dependencies.

## Building

```bash
cd upper-bound-lean
lake build
```

## Automation & AI Assistance

Offline numerical search identified the retuned square-lattice clipped-disk parameters ($M_c = 30$, $W_c = 38$, $T_{\min} = 60$) and degree-uniform rational margins over the pinned `prajaybasu/gamma-measure` framework (outside the trusted base; every inequality is verified inside Lean `v4.37.0-rc1`). AI assistance drafted and structured the Lean 4 proof scripts in `GammaQuarter676.lean` and `Gamma676Solution.lean`. See [`upper-bound-lean/formalization.yaml`](upper-bound-lean/formalization.yaml) for structured metadata.

---

## License

This repository is licensed under the [MIT License](LICENSE); see [NOTICE](NOTICE) for upstream attribution.
