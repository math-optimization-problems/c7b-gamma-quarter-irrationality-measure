module

public import GammaQuarter676

public section


theorem GammaQuarter676.main :
    (∀ ν : ℝ, 676192086804691384797 < ν → ∃ Q : ℤ, 2 ≤ Q ∧ ∀ p q : ℤ, Q ≤ q →
      (q : ℝ) ^ (-ν) ≤ |Real.Gamma (1 / 4) - (p : ℝ) / q|) ∧
    sSup {ν : ℝ | 0 < ν ∧ Set.Infinite {r : ℚ | 2 ≤ r.den ∧
      0 < |Real.Gamma (1 / 4) - (r : ℝ)| ∧
      |Real.Gamma (1 / 4) - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} ≤ 676192086804691384797 ∧
    (∀ p q : ℤ, 0 < q →
      let h := Real.log (max |(p : ℝ)| (q : ℝ))
      10 ^ 6 ≤ h →
        Real.exp (-676192086804691384797 * h) < |Real.Gamma (1 / 4) - (p : ℝ) / q|) :=
  GammaMeasure.Quarter676.quarter_main_676
