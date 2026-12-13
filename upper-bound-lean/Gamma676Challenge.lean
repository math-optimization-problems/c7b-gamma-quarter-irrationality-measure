module

public import Mathlib

public section

/-!
# Advertised statement: table-free effective irrationality measure for `Γ(1/4)`

Establishes an effective irrationality bound for `Real.Gamma (1 / 4)` with exponent
`J = 676192086804691384797` (`< 6.762 * 10^20`):
1. Every exponent `ν > J` yields an eventual `q ^ (-ν)` lower bound for all integer
   fractions `p / q`.
2. The supremum of exponents attained by infinitely many rational approximations is at most `J`.
3. Every fraction `p / q` (`q > 0`) of logarithmic height `h = log(max(|p|, q)) ≥ 10^6` satisfies
   `|Γ(1/4) - p / q| > exp(-J * h)`.
-/

/-- Table-free, zero-hypothesis effective irrationality upper bound `μ(Γ(1/4)) ≤ 676192086804691384797`. -/
theorem GammaQuarter676.main :
    (∀ ν : ℝ, 676192086804691384797 < ν → ∃ Q : ℤ, 2 ≤ Q ∧ ∀ p q : ℤ, Q ≤ q →
      (q : ℝ) ^ (-ν) ≤ |Real.Gamma (1 / 4) - (p : ℝ) / q|) ∧
    sSup {ν : ℝ | 0 < ν ∧ Set.Infinite {r : ℚ | 2 ≤ r.den ∧
      0 < |Real.Gamma (1 / 4) - (r : ℝ)| ∧
      |Real.Gamma (1 / 4) - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} ≤ 676192086804691384797 ∧
    (∀ p q : ℤ, 0 < q →
      let h := Real.log (max |(p : ℝ)| (q : ℝ))
      10 ^ 6 ≤ h →
        Real.exp (-676192086804691384797 * h) < |Real.Gamma (1 / 4) - (p : ℝ) / q|) := by
  sorry
