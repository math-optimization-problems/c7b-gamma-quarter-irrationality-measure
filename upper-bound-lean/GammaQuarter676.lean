module
public import GammaUniformArea
public import GammaUniformTails
public import GammaScalarArithmetic
public import GammaUniformDisk
public import GammaChartSeparation
public import GammaUniformTransport
public import GammaUniformPrime
public import GammaIrrationalityExponent
import all GammaDiskShape
public import Mathlib.Data.Nat.Sqrt

@[expose] public noncomputable section
namespace GammaMeasure.Quarter676
open Real Finset Scalar GammaMeasure.UniformLaw


def innerClip676 : ℝ := 19 + (1 / 2 - padding false) / 60
def outerClip676 : ℝ := 19 + (51 / 100 + padding false) / 60
def innerHeight676 : ℝ := 15 * latticeSpacing false
def outerHeight676 : ℝ := innerHeight676 + (latticeSpacing false / 2 + rowOffset false) / 60

private theorem area_scale (R h : ℝ) {t : ℝ} (ht : 0 < t) :
    clipArea (t * R) (t * h) = t ^ 2 * clipArea R h := by
  unfold clipArea; rw [mul_div_mul_left _ _ ht.ne']; ring

private theorem moment_scale (R h : ℝ) {t : ℝ} (ht : 0 < t) :
    clipMoment (t * R) (t * h) = t ^ 4 * clipMoment R h := by
  unfold clipMoment; rw [mul_div_mul_left _ _ ht.ne']; ring

private theorem clip_bounds676 :
    1 / 2 ≤ padding false ∧ padding false ≤ 1 ∧
    0 < innerClip676 ∧ 0 < outerClip676 ∧
    0 ≤ innerHeight676 ∧ innerHeight676 ≤ innerClip676 ∧
    0 ≤ outerHeight676 ∧ outerHeight676 ≤ outerClip676 := by
  have v := spacing_pos false
  have vu := (spacing_bounds false).2
  have off : 0 ≤ rowOffset false ∧ rowOffset false ≤ latticeSpacing false / 3 := by
    simp only [rowOffset, Bool.false_eq_true, ↓reduceIte]; constructor <;> linarith
  have sq := Real.sq_sqrt (by positivity : 0 ≤ 1 + latticeSpacing false ^ 2)
  have pos := sqrt_nonneg (1 + latticeSpacing false ^ 2)
  have bound := pow_le_pow_left₀ v.le vu 2
  unfold padding innerClip676 outerClip676 outerHeight676 innerHeight676
  unfold padding
  constructor
  · nlinarith [sq_nonneg (latticeSpacing false)]
  constructor
  · nlinarith
  repeat' apply And.intro
  all_goals nlinarith [off.1, off.2, sq_nonneg (latticeSpacing false)]

theorem scaled_geometry676 (t : ℕ) (floor : 60 ≤ t) :
    let I := diskColumns false (30 * t + 1) (38 * t + 1)
    let v := latticeSpacing false
    let A₀ := clipArea innerClip676 innerHeight676
    let A₁ := clipArea outerClip676 outerHeight676
    let I₁ := clipMoment outerClip676 outerHeight676
    (t : ℝ) ^ 2 * A₀ ≤ I.card * v ∧ I.card * v ≤ (t : ℝ) ^ 2 * A₁ ∧
      v * (∑ i ∈ I, ‖columnNode false 1 i‖ ^ 2) ≤ (t : ℝ) ^ 4 * I₁ := by
  intro I v A₀ A₁ I₁
  obtain ⟨pb, pu, rp, sp, hp, hr, op, os⟩ := clip_bounds676
  have tp : (60 : ℝ) ≤ t := by exact_mod_cast floor
  have pos : (0 : ℝ) < t := by linarith
  have vp := spacing_pos false
  have off : 0 ≤ rowOffset false := by unfold rowOffset; positivity
  have radiusL : (t : ℝ) * innerClip676 ≤ ((38 * t + 1 : ℕ) : ℝ) / 2 - padding false := by
    unfold innerClip676; push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr tp) (sub_nonneg.mpr pb)]
  have radiusU : ((38 * t + 1 : ℕ) : ℝ) / 2 + padding false < (t : ℝ) * outerClip676 := by
    unfold outerClip676; push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr tp) (by linarith : 0 ≤ 51 / 100 + padding false)]
  have rowL : (t : ℝ) * innerHeight676 ≤ ((15 * t : ℕ) : ℝ) * latticeSpacing false := by
    unfold innerHeight676; push_cast; linarith only
  have rowU : ((15 * t : ℕ) : ℝ) * latticeSpacing false + latticeSpacing false / 2 + rowOffset false ≤
      (t : ℝ) * outerHeight676 := by
    unfold outerHeight676 innerHeight676; push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr tp) (by linarith : 0 ≤ latticeSpacing false / 2 + rowOffset false)]
  have low := clipped_count_lower false (15 * t) (38 * t + 1) (mul_pos pos rp)
    (mul_nonneg pos.le hp) (mul_le_mul_of_nonneg_left hr pos.le) radiusL rowL
  have high := clipped_count_upper false (15 * t) (38 * t + 1) (mul_pos pos sp)
    (mul_nonneg pos.le op) (mul_le_mul_of_nonneg_left os pos.le) radiusU rowU
  have energy := clipped_node_energy_upper false (15 * t) (38 * t + 1) (mul_pos pos sp)
    (mul_nonneg pos.le op) (mul_le_mul_of_nonneg_left os pos.le) radiusU rowU
  rw [area_scale _ _ pos] at low high
  rw [moment_scale _ _ pos] at energy
  have indices : 2 * (15 * t) + 1 = 30 * t + 1 := by omega
  rw [indices] at low high energy
  refine ⟨low, high, ?_⟩
  apply le_trans _ energy
  apply mul_le_mul_of_nonneg_left _ vp.le
  apply le_add_of_nonneg_right
  positivity

theorem inner_area_positive676 : 0 < clipArea innerClip676 innerHeight676 := by
  obtain ⟨_, _, r, _, _, _, _, _⟩ := clip_bounds676
  have h : 0 < innerHeight676 := mul_pos (by norm_num) (spacing_pos false)
  have u := arcsin_pos.mpr (div_pos h r)
  have upper := arcsin_le_pi_div_two (innerHeight676 / innerClip676)
  have s := sin_nonneg_of_mem_Icc (show 2 * arcsin (innerHeight676 / innerClip676) ∈
    Set.Icc 0 π from ⟨by linarith, by linarith⟩)
  exact mul_pos (sq_pos_of_pos r) (by linarith)

theorem scaled_mean_square676 (t : ℕ) (floor : 60 ≤ t) :
    let I := diskColumns false (30 * t + 1) (38 * t + 1)
    diskMu2 I (columnNode false 1) ≤ (t : ℝ) ^ 2 *
      (clipMoment outerClip676 outerHeight676 / clipArea innerClip676 innerHeight676) := by
  intro I
  have area := inner_area_positive676
  obtain ⟨lo, _, energy⟩ := scaled_geometry676 t floor
  have tp : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have vp := spacing_pos false
  have nc : (0 : ℝ) < I.card := by
    change (t : ℝ) ^ 2 * _ ≤ (I.card : ℝ) * _ at lo
    have := (mul_pos (sq_pos_of_pos tp) area).trans_le lo
    exact (mul_pos_iff_of_pos_right vp).1 this
  have eqn (i : ℤ × ℤ) : ‖columnNode false 1 i‖ ^ 2 ≥ 0 := sq_nonneg _
  have nn := Finset.sum_nonneg (s := I) (fun i _ => eqn i)
  unfold diskMu2
  apply (div_le_iff₀ nc).2
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ area]
  change (t : ℝ) ^ 2 * _ ≤ (I.card : ℝ) * _ at lo
  have scale := mul_le_mul_of_nonneg_left lo nn
  have outside := mul_le_mul_of_nonneg_right energy (Nat.cast_nonneg (α := ℝ) I.card)
  apply le_of_mul_le_mul_left (a := (t : ℝ) ^ 2) _ (sq_pos_of_pos tp)
  nlinarith only [scale, outside]

theorem physical_moments676 (t : ℕ) (floor : 60 ≤ t) {ω : ℝ} (hp : 0 ≤ ω) :
    let I := diskColumns false (30 * t + 1) (38 * t + 1)
    diskMu1 I (columnNode false ω) ≤ 0 ∧
    diskMu2 I (columnNode false ω) ≤ (ω * (t : ℝ)) ^ 2 *
      (clipMoment outerClip676 outerHeight676 / clipArea innerClip676 innerHeight676) := by
  intro I
  refine ⟨by simpa using disk_centroid_uniform false hp (30 * t + 1) (38 * t + 1), ?_⟩
  have scaled := mul_le_mul_of_nonneg_left (scaled_mean_square676 t floor) (sq_nonneg ω)
  rw [column_second_moment] at scaled ⊢
  simpa only [one_pow, one_mul, mul_div_assoc, mul_pow, mul_assoc] using scaled

theorem physical_neighbours676 (t : ℕ) (floor : 60 ≤ t) :
    let n := (diskColumns false (30 * t + 1) (38 * t + 1)).card - 1
    let c := π / latticeSpacing false
    (n : ℝ) / 2 * log (n / c) + n * (log (9 / 10) - 1 / 2) - 900 ≤
      certificateNeighborSum .logarithm false n ∧
    certificateNeighborSum .reciprocal false n ≤ n / 8 + 400 ∧
      certificateNeighborSum .reciprocalSquare false n ≤ n / 64 + 400 := by
  intro n c
  have fits : (2 * 0 + 1) ^ 2 + (2 * (15 * t) + 1) ^ 2 ≤ (38 * t + 1) ^ 2 := by nlinarith
  have count := strip_disk_lower false (15 * t) 0 (38 * t + 1) fits
  simp only [Nat.mul_zero, zero_add, Nat.mul_one, ← Nat.mul_assoc] at count
  norm_num at count
  have hn : 400 ≤ n := by dsimp [n]; omega
  have ⟨r1, r2⟩ := reciprocal_sums false n
  exact ⟨logarithmic_sum false n hn, r1, r2⟩


def angle676 (outer : Bool) (ratio : Value) : Value :=
  if outer then arcsine ratio 0.909293250 0.909293460
  else arcsine ratio 0.910184680 0.910184890

def areaMoment676 (outer : Bool) (radius height : Value) : Value × Value :=
  let u := angle676 outer (height / radius)
  let s := sine (2 * u)
  (radius ^ (2 : ℕ) * (2 * u + s), radius ^ (4 : ℕ) * (u + s / 3 - sine (4 * u) / 12))

def geometry676 : Value × Value × Value :=
  let v : Value := 1
  let e : Value := 1 / 60
  let pad := root (1 + v ^ (2 : ℕ)) / 2
  let ri := 19 + (1 / 2 - pad) * e
  let ro := 19 + (51 / 100 + pad) * e
  let ai := (areaMoment676 false ri (15 * v)).1
  let outer := areaMoment676 true ro (15 * v + (v / 2) * e)
  (ai / v, outer.1 / v, root (outer.2 / ai))

theorem geometry676_spec :
    geometry676.1.val = clipArea innerClip676 innerHeight676 / latticeSpacing false ∧
    geometry676.2.1.val = clipArea outerClip676 outerHeight676 / latticeSpacing false ∧
    geometry676.2.2.val = sqrt (clipMoment outerClip676 outerHeight676 /
      clipArea innerClip676 innerHeight676) := by
  have ang (outer : Bool) (x : Value) : (angle676 outer x).val = arcsin x.val := by
    cases outer <;> rfl
  have sn (x : Value) : (sine x).val = sin x.val := rfl
  have sq (x : Value) : (root x).val = sqrt x.val := rfl
  norm_num [geometry676, areaMoment676, clipArea, clipMoment, innerClip676, outerClip676,
    innerHeight676, outerHeight676, padding, rowOffset, latticeSpacing, ang, sn, sq, div_eq_mul_inv]

def countLo676 : ℚ := 1006.602
def countHi676 : ℚ := 1008.635
def rmsHi676 : ℚ := 12.8608
def maxScale676 : ℚ := 240832

theorem geometry676_ranges :
    (countLo676 : ℝ) ≤ geometry676.1.val ∧
    geometry676.2.1.val ≤ countHi676 ∧
    geometry676.2.2.val ≤ rmsHi676 := by
  have check : geometry676.1.ok && geometry676.2.1.ok && geometry676.2.2.ok &&
      decide (countLo676 ≤ geometry676.1.lo ∧ geometry676.2.1.hi ≤ countHi676 ∧
        geometry676.2.2.hi ≤ rmsHi676) := by
    decide +kernel
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at check
  obtain ⟨⟨⟨v, w⟩, z⟩, lo, hi, rms⟩ := check
  exact ⟨(by exact_mod_cast lo : (countLo676 : ℝ) ≤ geometry676.1.lo).trans (geometry676.1.sound v).1,
    (geometry676.2.1.sound w).2.trans (by exact_mod_cast hi),
    (geometry676.2.2.sound z).2.trans (by exact_mod_cast rms)⟩


def scale676 (d : ℕ) : ℕ := max 60 ((d - 1).sqrt + 1)
def degreeCap676 : ℕ := 58000000000
def slopeFactor676 : ℕ := 14171

theorem scale676_bounds (d D : ℕ) (h : 1 ≤ d) (cap : d ≤ D) :
    60 ≤ scale676 d ∧ scale676 d ≤ scale676 D ∧ d ≤ (scale676 d) ^ 2 ∧
      (scale676 d) ^ 3 ≤ max (60 ^ 3) (scale676 D + 7) * d := by
  let m := (d - 1).sqrt
  have lo : m ^ 2 < d := by have bound : m ^ 2 ≤ d - 1 := Nat.sqrt_le' _; omega
  have hi : d ≤ (m + 1) ^ 2 := by have bound : d - 1 < (m + 1) ^ 2 := Nat.lt_succ_sqrt' _; omega
  have mono : scale676 d ≤ scale676 D :=
    max_le_max_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 1)
  have small := le_max_left 60 (m + 1)
  have large := le_max_right 60 (m + 1)
  refine ⟨small, mono, hi.trans (Nat.pow_le_pow_left large _), ?_⟩
  by_cases hm : m + 1 ≤ 60
  · rw [show scale676 d = 60 from max_eq_left hm]
    exact (Nat.le_mul_of_pos_right _ h).trans (Nat.mul_le_mul_right d (le_max_left _ _))
  · have eqn : scale676 d = m + 1 := max_eq_right (by omega)
    have md : m ≤ d := by nlinarith only [lo, Nat.le_mul_self m]
    have hmD : m ≤ scale676 D := by omega
    have cube : (m + 1) ^ 3 ≤ (m + 7) * d := by
      nlinarith only [lo, md, h, Nat.mul_le_mul_left m lo.le]
    rw [eqn]
    have bound : m + 7 ≤ max (60 ^ 3) (scale676 D + 7) :=
      (by omega : m + 7 ≤ scale676 D + 7).trans (le_max_right _ _)
    exact cube.trans (Nat.mul_le_mul_right d bound)

theorem scale676_at_cap : scale676 degreeCap676 = 240832 := by
  simp only [scale676, degreeCap676]
  apply le_antisymm
  · apply max_le (by decide)
    apply Nat.succ_le_of_lt
    rw [Nat.sqrt_lt']
    decide
  · apply le_trans _ (le_max_right ..)
    exact Nat.succ_le_succ ((Nat.le_sqrt').2 (by decide))

def cell676 (d : ℕ) : DiskCell :=
  let t := scale676 d
  let M := 30 * t + 1
  let W := 38 * t + 1
  let I := diskColumns false M W
  ⟨d, d, M, W, 52 * M, 18, 37, 9 * t, slopeFactor676 * t ^ 3, I.card,
    (∑ i ∈ I, diskEnergy false i.1 i.2).toNat, (∑ i ∈ I, ordinate false i.2).natAbs⟩

private theorem cardinal676 (t : ℕ) (ht : 60 ≤ t) :
    2 ≤ (diskColumns false (30 * t + 1) (38 * t + 1)).card := by
  have fits : (2 * (8 * t) + 1) ^ 2 + (2 * (15 * t) + 1) ^ 2 ≤ (38 * t + 1) ^ 2 := by
    nlinarith [Nat.le_mul_self t]
  have inc := strip_disk_lower false (15 * t) (8 * t) (38 * t + 1) fits
  simp only [← Nat.mul_assoc] at inc
  norm_num at inc
  nlinarith [inc]

private theorem energy_pos676 (t : ℕ) (ht : 60 ≤ t) :
    0 < ∑ i ∈ diskColumns false (30 * t + 1) (38 * t + 1), diskEnergy false i.1 i.2 := by
  let I := diskColumns false (30 * t + 1) (38 * t + 1)
  have w : (3 : ℤ) ≤ ((38 * t + 1 : ℕ) : ℤ) := by omega
  have mem : ((1, 0) : ℤ × ℤ) ∈ I := by
    simp only [I, diskColumns, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by simp; omega, by simp; omega⟩⟩, ?_, ?_⟩
    · decide
    · have w2 : (3 : ℤ) ^ 2 ≤ ((38 * t + 1 : ℕ) : ℤ) ^ 2 := by nlinarith
      have low : diskEnergy false 1 0 ≤ 12 := by decide
      exact low.trans (by nlinarith)
  have nonneg (i : ℤ × ℤ) : 0 ≤ diskEnergy false i.1 i.2 := by unfold diskEnergy; positivity
  have le := Finset.single_le_sum (f := fun i : ℤ × ℤ => diskEnergy false i.1 i.2)
    (fun i _ => nonneg i) mem
  exact lt_of_lt_of_le (by decide : 0 < diskEnergy false 1 0) le

theorem valid676 (d : ℕ) (hd : 1 ≤ d) (cap : d ≤ degreeCap676) :
    (cell676 d).valid = true := by
  obtain ⟨ht, bound, _, _⟩ := scale676_bounds d degreeCap676 hd cap
  have top : scale676 degreeCap676 ≤ 240832 := by rw [scale676_at_cap]
  have hc := cardinal676 (scale676 d) ht
  have he := energy_pos676 (scale676 d) ht
  have hs : 0 < slopeFactor676 * (scale676 d) ^ 3 := by
    have : 0 < slopeFactor676 := by decide
    positivity
  simp only [DiskCell.valid, cell676, Bool.and_eq_true, beq_iff_eq]
  repeat' apply And.intro
  all_goals try apply decide_eq_true
  all_goals first | exact hs | omega

structure Valid676 (i : NormalizedInput) : Prop where
  t : 60 ≤ i.scale ∧ i.scale ≤ maxScale676
  d : 0 ≤ i.dimension ∧ i.dimension ≤ 1
  n : (countLo676 : ℝ) ≤ i.count ∧ i.count ≤ countHi676
  m₁ : 0 ≤ i.centroid ∧ i.centroid ≤ 0
  m₂ : 0 ≤ i.moment ∧ i.moment ≤ ((rmsHi676) ^ 2 : ℚ)
  ω : 2 ≤ i.period ∧ i.period ≤ 6

def physicalInput676 (d : ℕ) : NormalizedInput :=
  let t : ℝ := scale676 d
  let I := (cell676 d).I false
  let ω := chartOmega false
  ⟨t, d / t ^ 2, I.card / t ^ 2, diskMu1 I (DiskCell.node false) / (ω * t),
    diskMu2 I (DiskCell.node false) / (ω * t) ^ 2, ω⟩

theorem physical676_valid {d : ℕ} (hd : 1 ≤ d) (cap : d ≤ degreeCap676) :
    Valid676 (physicalInput676 d) := by
  let t := scale676 d
  let I := (cell676 d).I false
  let ω := chartOmega false
  obtain ⟨floor, upper, dim, _⟩ := scale676_bounds d degreeCap676 hd cap
  have floor' : (60 : ℝ) ≤ t := by exact_mod_cast floor
  have tp : 0 < (t : ℝ) := by linarith
  have tp2 := sq_pos_of_pos tp
  have tmax : (scale676 degreeCap676 : ℝ) ≤ maxScale676 := by
    rw [scale676_at_cap]; norm_num [maxScale676]
  have vp := spacing_pos false
  have ⟨op, ou⟩ := chart_period_bounds false
  have op' : 0 < ω := by dsimp [ω]; linarith
  have top : ω ≤ 6 := by
    have := (div_lt_iff₀ pi_pos).mp ou
    dsimp [ω]; linarith [pi_lt_four]
  have ⟨nl, nu, _⟩ := scaled_geometry676 t floor
  have ⟨ml, mu⟩ := physical_moments676 t floor op'.le
  have ⟨gl, gu, gr⟩ := geometry676_ranges
  obtain ⟨cl, cu, cr⟩ := geometry676_spec
  rw [cl] at gl; rw [cu] at gu; rw [cr] at gr
  have countL := (le_div_iff₀ vp).mp gl
  have countU := (div_le_iff₀ vp).mp gu
  have lb := mul_le_mul_of_nonneg_left countL tp2.le
  have ub := mul_le_mul_of_nonneg_left countU tp2.le
  change (t : ℝ) ^ 2 * _ ≤ (I.card : ℝ) * _ at nl
  change (I.card : ℝ) * _ ≤ (t : ℝ) ^ 2 * _ at nu
  have den := mul_pos op' tp
  have rmsB := (sqrt_le_iff).mp gr
  constructor
  · exact ⟨floor', (by exact_mod_cast upper : (t : ℝ) ≤ scale676 degreeCap676).trans tmax⟩
  · exact ⟨div_nonneg (Nat.cast_nonneg _) tp2.le, (div_le_one tp2).mpr (by exact_mod_cast dim)⟩
  · change (countLo676 : ℝ) ≤ (I.card : ℝ) / (t : ℝ) ^ 2 ∧ (I.card : ℝ) / (t : ℝ) ^ 2 ≤ (countHi676 : ℝ)
    rw [le_div_iff₀ tp2, div_le_iff₀ tp2]
    constructor
    · apply le_of_mul_le_mul_right (a := latticeSpacing false) _ vp; nlinarith only [lb, nl]
    · apply le_of_mul_le_mul_right (a := latticeSpacing false) _ vp; nlinarith only [ub, nu]
  · change 0 ≤ diskMu1 I _ / _ ∧ _ ≤ 0
    constructor
    · exact div_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) den.le
    · apply (div_le_iff₀ den).mpr
      rw [zero_mul]
      exact ml
  · constructor
    · exact div_nonneg (div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)
    · change diskMu2 I _ / (ω * (t : ℝ)) ^ 2 ≤ _
      push_cast
      change diskMu2 I (DiskCell.node false) ≤ (ω * (t : ℝ)) ^ 2 * _ at mu
      rw [mul_comm ((ω * (t : ℝ)) ^ 2)] at mu
      exact ((div_le_iff₀ (sq_pos_of_pos den)).mpr mu).trans rmsB.2
  · exact ⟨op, top⟩

def budgetProgram676 : BoxFamily × BoxFamily :=
  let t := BoxFamily.coord NormalizedInput.scale 60 maxScale676
  let d := BoxFamily.coord NormalizedInput.dimension 0 1
  let N := BoxFamily.coord NormalizedInput.count countLo676 countHi676
  let m₁ := BoxFamily.coord NormalizedInput.centroid 0 0
  let m₂ := BoxFamily.coord NormalizedInput.moment 0 (rmsHi676 ^ 2)
  let ω := BoxFamily.coord NormalizedInput.period 2 6
  let e := 1 / t
  let e2 := e ^ (2 : ℕ)
  let x := 9000000 * t
  let bs := 52 * (30 + e)
  let b := bs * t
  let K := (30 + e) * t + 4
  let A := (9 / 5) / (52 + 1 / ((30 + e) * t)) + 1 / x
  let Z := 4 * A * 52 + 3 * 52 / x + 1 / x
  let lx := BoxFamily.log (5 / 4)
  let ρ := BoxFamily.log 4 + A * lx + bs * BoxFamily.log (4 * K) / 9000000
  let col := A * lx + bs / 9 + bs * BoxFamily.log (3 * K) / 9000000
  let ell := BoxFamily.log 4 + BoxFamily.constant (rat (103883 / 100000)) * (1 + BoxFamily.log b)
  let q : BoxFamily := 5 / 4
  let cost := d * ((1 + q) * col + (Z + q) * ell) + q * ρ * e2 +
    (1 + q) * (d + e2) * BoxFamily.log ((A * x + 1) * (b + 1)) / (2 * x) + BoxFamily.log 3 * e2 / x
  let rad := 19 + e / 2
  let r := 19 + 3 * e / 2
  let out := (37 / 10) * r
  let v := BoxFamily.constant (1 : Value)
  let σ (w : BoxFamily) := BoxFamily.log 8 * e2 + (BoxFamily.constant piBox) * (w + e / ω) ^ (2 : ℕ) / (2 * v)
  let cf := 2 * A + bs / 9000000
  let growth := cf * σ out + A * BoxFamily.log 3 * e2 + bs / 9000000 * BoxFamily.log (1 + 2 * ω * t * out) * e2
  let common := cf * σ r + A * lx * e2 + (BoxFamily.log (8 / 7) + BoxFamily.log b) * e2 / x +
    bs * BoxFamily.log (4 * K) / 9000000 * e2
  let V (w : BoxFamily) := w ^ (2 : ℕ) + m₂ + 2 * w * m₁
  let vs := 100 / (1369 * r)
  let gain := N * (BoxFamily.log (out / BoxFamily.sqrt (V r)) - vs * m₁ - vs ^ (2 : ℕ) * m₂ / (2 * (1 - vs * rad)))
  let n := N - e2
  let c := (BoxFamily.constant piBox) / v
  let X (w : BoxFamily) := n * (BoxFamily.log ((1 + e2 / n) * c * V w / n) / 2 + 1 / 2 - BoxFamily.log (9 / 10)) +
    e2 * (900 + BoxFamily.log (ω * (w + rad) * t))
  let hermite := BoxFamily.max (X r) (X out - gain) + (n / 8 + 400 * e2) / 2 + (n / 64 + 400 * e2) / 4 +
    BoxFamily.log (2 * N * t ^ (2 : ℕ) * x * x) * e2 / x
  let err := BoxFamily.max (hermite + BoxFamily.log 64 * e2) (Z * BoxFamily.log 64 * e2) + common
  (gain - cost - growth, 14171 - (9 + e / 1000000) * (cost + err))

theorem normalized676_positive (i : NormalizedInput) :
    0 < (budgetProgram676.1.atInput i).val ∧ 0 < (budgetProgram676.2.atInput i).val := by
  have lower (a : BoxFamily) (h : (a.atInput default).ok && decide (0 < (a.atInput default).lo)) :
      0 < (a.atInput i).val := by
    apply lt_of_le_of_lt (by norm_num : (0 : ℝ) ≤ ((0 : ℚ) : ℝ))
    apply lower_of_check
    obtain ⟨l, _, k⟩ := a.independent i default
    rwa [l, k]
  exact ⟨lower budgetProgram676.1 (by decide +kernel),
    lower budgetProgram676.2 (by decide +kernel)⟩


namespace N676
def e (i : NormalizedInput) := 1 / i.scale
def x (i : NormalizedInput) := 9000000 * i.scale
def bs (i : NormalizedInput) := 52 * (30 + e i)
def b (i : NormalizedInput) := bs i * i.scale
def K (i : NormalizedInput) := (30 + e i) * i.scale + 4
def A (i : NormalizedInput) := (9 / 5) / (52 + 1 / ((30 + e i) * i.scale)) + 1 / x i
def Z (i : NormalizedInput) := 4 * A i * 52 + 3 * 52 / x i + 1 / x i
def lx : ℝ := log (5 / 4)
def ρ (i : NormalizedInput) := log 4 + A i * lx + bs i * log (4 * K i) / 9000000
def col (i : NormalizedInput) := A i * lx + bs i / 9 + bs i * log (3 * K i) / 9000000
def ell (i : NormalizedInput) := log 4 + (103883 / 100000) * (1 + log (b i))
def cost (i : NormalizedInput) :=
  let q : ℝ := 5 / 4
  i.dimension * ((1 + q) * col i + (Z i + q) * ell i) + q * ρ i * (e i) ^ 2 +
    (1 + q) * (i.dimension + (e i) ^ 2) * log ((A i * x i + 1) * (b i + 1)) / (2 * x i) + log 3 * (e i) ^ 2 / x i
def rad (i : NormalizedInput) := 19 + e i / 2
def r (i : NormalizedInput) := 19 + 3 * e i / 2
def σ (i : NormalizedInput) (w : ℝ) := log 8 * (e i) ^ 2 + π * (w + e i / i.period) ^ 2 / (2 * latticeSpacing false)
def cf (i : NormalizedInput) := 2 * A i + bs i / 9000000
def growth (i : NormalizedInput) :=
  let w := (37 / 10) * r i
  cf i * σ i w + A i * log 3 * (e i) ^ 2 + bs i / 9000000 * log (1 + 2 * i.period * i.scale * w) * (e i) ^ 2
def common (i : NormalizedInput) :=
  cf i * σ i (r i) + A i * lx * (e i) ^ 2 + (log (8 / 7) + log (b i)) * (e i) ^ 2 / x i +
    bs i * log (4 * K i) / 9000000 * (e i) ^ 2
def V (i : NormalizedInput) (w : ℝ) := w ^ 2 + i.moment + 2 * w * i.centroid
def vs (i : NormalizedInput) := 100 / (1369 * r i)
def gain (i : NormalizedInput) :=
  i.count * (log ((37 / 10) * r i / sqrt (V i (r i))) - vs i * i.centroid -
    (vs i) ^ 2 * i.moment / (2 * (1 - vs i * rad i)))
def n (i : NormalizedInput) := i.count - (e i) ^ 2
def X (i : NormalizedInput) (w : ℝ) :=
  let c := π / latticeSpacing false
  n i * (log ((1 + (e i) ^ 2 / n i) * c * V i w / n i) / 2 + 1 / 2 - log (9 / 10)) +
    (e i) ^ 2 * (900 + log (i.period * (w + rad i) * i.scale))
def hermite (i : NormalizedInput) :=
  max (X i (r i)) (X i ((37 / 10) * r i) - gain i) + (n i / 8 + 400 * (e i) ^ 2) / 2 +
    (n i / 64 + 400 * (e i) ^ 2) / 4 + log (2 * i.count * i.scale ^ 2 * x i * x i) * (e i) ^ 2 / x i
def error (i : NormalizedInput) :=
  max (hermite i + log 64 * (e i) ^ 2) (Z i * log 64 * (e i) ^ 2) + common i
end N676

theorem normalized676_slacks {i : NormalizedInput} (v : Valid676 i) :
    0 < N676.gain i - N676.cost i - N676.growth i ∧
    0 < (slopeFactor676 : ℝ) - (9 + N676.e i / 1000000) * (N676.cost i + N676.error i) := by
  have h := normalized676_positive i
  have rt (x : Value) : (root x).val = sqrt x.val := rfl
  have lg (x : Value) : (logarithm x).val = log x.val := rfl
  have mx (x y : Value) : (maximum x y).val = max x.val y.val := rfl
  have u : (rangeValue i.scale 60 maxScale676).val = i.scale := rangeValue_val (by simpa using v.t)
  have d : (rangeValue i.dimension 0 1).val = i.dimension := rangeValue_val (by simpa using v.d)
  have m₁ : (rangeValue i.centroid 0 0).val = i.centroid := rangeValue_val (by simpa using v.m₁)
  have m₂ := rangeValue_val (v := i.moment) (l := 0) (u := rmsHi676 ^ 2) (by simpa using v.m₂)
  have ω : (rangeValue i.period 2 6).val = i.period := rangeValue_val (by simpa using v.ω)
  have cnt := rangeValue_val v.n
  simpa only [budgetProgram676, BoxFamily.at_plus, BoxFamily.at_minus, BoxFamily.at_times,
    BoxFamily.at_divide, BoxFamily.at_sqrt, BoxFamily.at_pow, BoxFamily.at_log, BoxFamily.at_max,
    BoxFamily.at_coord, BoxFamily.at_num, BoxFamily.at_constant, slopeFactor676,
    N676.e, N676.x, N676.bs, N676.b, N676.K, N676.A, N676.Z, N676.lx, N676.ρ, N676.col,
    N676.ell, N676.cost, N676.rad, N676.r, N676.σ, N676.cf, N676.growth, N676.common,
    N676.V, N676.vs, N676.gain, N676.n, N676.X, N676.hermite, N676.error, latticeSpacing,
    ↓reduceIte, Bool.false_eq_true, val_add, val_mul, val_sub, val_div, val_pow, val_num,
    rat_val, rt, lg, mx, u, d, m₁, m₂, ω, cnt, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    Rat.cast_div, Rat.cast_ofNat, show piBox.val = π from rfl] using h

structure Realization676 (c : DiskCell) (i : NormalizedInput) : Prop where
  tp : 0 < i.scale
  wp : 0 < i.period
  period : chartOmega false = i.period
  dim : (c.upperDegree : ℝ) = i.dimension * i.scale ^ 2
  card : ((c.I false).card : ℝ) = i.count * i.scale ^ 2
  count : 2 ≤ (c.I false).card
  m₁ : diskMu1 (c.I false) (DiskCell.node false) = (i.period * i.scale) * i.centroid
  m₂ : diskMu2 (c.I false) (DiskCell.node false) = (i.period * i.scale) ^ 2 * i.moment
  x : c.x = N676.x i
  A : c.A = N676.A i
  Z : c.V = N676.Z i
  Q : c.Q = 5 / 4
  rows : (c.rows : ℝ) + 4 = N676.K i
  b : (c.verticalDegree : ℝ) = N676.b i
  jet : (c.jetScale : ℝ) = 9 * i.scale
  rad : c.radius false = i.period * i.scale * N676.rad i
  inner : c.inner false = i.period * i.scale * N676.r i
  outer : c.outer false = i.period * i.scale * ((37 / 10) * N676.r i)
  slope : (c.slope : ℝ) = (slopeFactor676 : ℝ) * i.scale ^ 3

theorem realize676 {d : ℕ} (hd : 1 ≤ d) (cap : d ≤ degreeCap676) :
    Realization676 (cell676 d) (physicalInput676 d) := by
  let t : ℝ := scale676 d
  let ω := chartOmega false
  let c := cell676 d
  have h : 0 < t := by
    have h : (60 : ℝ) ≤ t := by dsimp [t]; exact_mod_cast (scale676_bounds d _ hd cap).1
    linarith
  have o : 0 < ω := by have := (chart_period_bounds false).1; dsimp [ω]; linarith
  have hrow : 0 < (30 * t + 1) := by positivity
  have eqb : (30 + 1 / t) * t = 30 * t + 1 := by field_simp
  have eqA : (9 / 5 : ℝ) * (30 * t + 1) / (52 * (30 * t + 1) + 1) =
      (9 / 5) / (52 + 1 / ((30 + 1 / t) * t)) := by
    rw [eqb]
    have den : 52 + 1 / (30 * t + 1) ≠ 0 := by positivity
    have den' : 52 * (30 * t + 1) + 1 ≠ 0 := by positivity
    field_simp
  have card : 2 ≤ (c.I false).card := cardinal676 (scale676 d) (scale676_bounds d _ hd cap).1
  have hx : (cell676 d).x = N676.x (physicalInput676 d) := by
    change (((9 * scale676 d : ℕ) : ℝ) * 1000000) = 9000000 * t
    push_cast; dsimp [t]; ring
  have ha : (cell676 d).A = N676.A (physicalInput676 d) := by
    unfold DiskCell.A N676.A
    rw [hx]
    congr 1
    change (18 : ℝ) / 10 * ((30 * scale676 d + 1 : ℕ) : ℝ) / (((52 * (30 * scale676 d + 1) : ℕ) : ℝ) + 1) = _
    push_cast
    rw [show (18 : ℝ) / 10 = 9 / 5 by norm_num]
    exact eqA
  constructor
  · exact h
  · exact o
  · rfl
  · change (d : ℝ) = d / t ^ 2 * t ^ 2; field_simp
  · change ((c.I false).card : ℝ) = ((c.I false).card : ℝ) / t ^ 2 * t ^ 2; field_simp
  · exact card
  · change _ = (ω * t) * (_ / (ω * t)); field_simp
  · change _ = (ω * t) ^ 2 * (_ / (ω * t) ^ 2); field_simp
  · exact hx
  · exact ha
  · unfold DiskCell.V N676.Z
    rw [hx, ha]
    change (4 * _ * ((52 * (30 * scale676 d + 1) : ℕ) : ℝ) +
      3 * ((52 * (30 * scale676 d + 1) : ℕ) : ℝ) / (9000000 * t)) /
        ((30 * scale676 d + 1 : ℕ) : ℝ) + 1 / (9000000 * t) = _
    push_cast
    change (4 * _ * (52 * (30 * t + 1)) + 3 * (52 * (30 * t + 1)) / (9000000 * t)) / (30 * t + 1) +
      1 / (9000000 * t) = 4 * N676.A (physicalInput676 d) * 52 + 3 * 52 / (9000000 * t) + 1 / (9000000 * t)
    field_simp
  · norm_num [DiskCell.Q, DiskCell.rankRatio, cell676]
  · change ((30 * scale676 d + 1 : ℕ) : ℝ) + 4 = ((30 + 1 / t) * t) + 4
    rw [eqb]; push_cast; rfl
  · change ((52 * (30 * scale676 d + 1) : ℕ) : ℝ) = 52 * (30 + 1 / t) * t
    rw [mul_assoc, eqb]; push_cast; rfl
  · change ((9 * scale676 d : ℕ) : ℝ) = 9 * t; push_cast; rfl
  · change ω * ((38 * scale676 d + 1 : ℕ) : ℝ) / 2 = ω * t * (19 + (1 / t) / 2)
    push_cast; simp only [show ((scale676 d : ℕ) : ℝ) = t from rfl]; field_simp; ring
  · change ω * ((38 * scale676 d + 1 : ℕ) : ℝ) / 2 + ω = ω * t * (19 + 3 * (1 / t) / 2)
    push_cast; simp only [show ((scale676 d : ℕ) : ℝ) = t from rfl]; field_simp; ring
  · change (ω * ((38 * scale676 d + 1 : ℕ) : ℝ) / 2 + ω) * 37 / 10 =
      ω * t * ((37 / 10) * (19 + 3 * (1 / t) / 2))
    push_cast; simp only [show ((scale676 d : ℕ) : ℝ) = t from rfl]; field_simp; ring
  · change ((slopeFactor676 * (scale676 d) ^ 3 : ℕ) : ℝ) = _ * t ^ 3; push_cast; rfl

theorem Realization676.arithmetic {c : DiskCell} {i : NormalizedInput} (h : Realization676 c i) :
    c.cost false + log 3 / c.x = i.scale ^ 2 * N676.cost i ∧
    c.growth false = i.scale ^ 2 * N676.growth i ∧
    c.common false = i.scale ^ 2 * N676.common i := by
  have tp := h.tp; have wp := h.wp
  have xp : 0 < N676.x i := by unfold N676.x; positivity
  have lx : log (xFactor false) = N676.lx := by simp [xFactor, N676.lx]
  have ba : N676.b i / N676.x i = N676.bs i / 9000000 := by unfold N676.b N676.x; field_simp
  have bj : N676.b i / (9 * i.scale) = N676.bs i / 9 := by unfold N676.b; field_simp
  have hat (z : ℝ) : c.height false z = z * N676.ell i + N676.col i := by
    unfold DiskCell.height heightRate N676.col N676.ell
    rw [h.A, h.b, h.jet, h.x, h.rows, lx, bj]
    rw [show N676.b i * log (3 * N676.K i) / N676.x i = (N676.b i / N676.x i) * log (3 * N676.K i) by ring, ba]
    ring
  have ini : c.initial false = N676.ρ i := by
    unfold DiskCell.initial initialRate N676.ρ
    rw [h.A, h.b, h.x, h.rows, lx,
      show N676.b i * log (4 * N676.K i) / N676.x i = (N676.b i / N676.x i) * log (4 * N676.K i) by ring, ba]
    ring
  have sig (w : ℝ) : DiskCell.logSigma false (i.period * i.scale * w) = i.scale ^ 2 * N676.σ i w := by
    unfold DiskCell.logSigma N676.σ N676.e; rw [h.period]; field_simp
  have coeff : 2 * c.A + (c.verticalDegree : ℝ) / c.x = N676.cf i := by rw [h.A, h.b, h.x, ba]; rfl
  constructor
  · unfold DiskCell.cost DiskCell.dimRate
    rw [hat, hat, ini, h.dim, h.Q, h.A, h.Z, h.b, h.x]
    unfold N676.cost N676.e; field_simp; ring
  constructor
  · unfold DiskCell.growth outerRate sigmaRate
    rw [coeff, h.outer, sig, h.A, h.b, h.x]
    unfold N676.growth N676.e
    have bt : N676.b i = N676.bs i * i.scale := rfl
    rw [bt]; unfold N676.x; ring_nf; field_simp; ring
  · unfold DiskCell.common commonErrorRate sigmaRate
    rw [coeff, h.inner, sig, h.A, h.b, h.rows, h.x, lx]
    unfold N676.common N676.e
    have term : N676.b i * log (4 * N676.K i) / N676.x i = N676.bs i * log (4 * N676.K i) / 9000000 := by
      rw [show N676.b i * _ / N676.x i = N676.b i / N676.x i * log (4 * N676.K i) by ring, ba]; ring
    rw [add_div, term]; field_simp; ring

theorem Realization676.diskV_eq {c : DiskCell} {i : NormalizedInput} (h : Realization676 c i) (w : ℝ) :
    diskV (c.I false) (DiskCell.node false) (i.period * i.scale * w) =
      (i.period * i.scale) ^ 2 * N676.V i w := by
  unfold diskV N676.V; rw [h.m₁, h.m₂]; ring

theorem Realization676.gain_eq {c : DiskCell} {i : NormalizedInput} (h : Realization676 c i) :
    c.gain false = i.scale ^ 2 * N676.gain i := by
  have ht := h.tp; have hp := h.wp
  have hr : 0 < N676.r i := by unfold N676.r N676.e; positivity
  let w := i.period * i.scale
  have wp : 0 < w := mul_pos hp ht
  have lhs : (w * N676.r i) / (w * ((37 / 10) * N676.r i)) ^ 2 = N676.vs i / w := by
    unfold N676.vs; field_simp; norm_num
  have lratio : w * ((37 / 10) * N676.r i) / sqrt (w ^ 2 * N676.V i (N676.r i)) =
      (37 / 10) * N676.r i / sqrt (N676.V i (N676.r i)) := by
    rw [sqrt_mul (sq_nonneg w), sqrt_sq wp.le, mul_div_mul_left _ _ wp.ne']
  unfold DiskCell.gain diskGain N676.gain
  rw [h.inner, h.outer, h.rad, h.m₁, h.m₂, h.card, h.diskV_eq]
  simp only [show i.period * i.scale = w from rfl]
  rw [lhs, lratio]
  rw [show N676.vs i / w * (w * N676.rad i) = N676.vs i * N676.rad i by field_simp]
  rw [show N676.vs i / w * (w * i.centroid) = N676.vs i * i.centroid by field_simp]
  rw [show (N676.vs i / w) ^ 2 * (w ^ 2 * i.moment) = (N676.vs i) ^ 2 * i.moment by field_simp]
  ring

theorem Realization676.hermite_le {c : DiskCell} {i : NormalizedInput}
    (h : Realization676 c i) (bound : Valid676 i)
    (neighbours :
      let n := (c.I false).card - 1
      (n : ℝ) / 2 * log (n / (π / latticeSpacing false)) + n * (log (9 / 10) - 1 / 2) - 900 ≤
          certificateNeighborSum .logarithm false n ∧
      certificateNeighborSum .reciprocal false n ≤ n / 8 + 400 ∧
      certificateNeighborSum .reciprocalSquare false n ≤ n / 64 + 400) :
    c.hermite false ≤ i.scale ^ 2 * N676.hermite i := by
  let n := (c.I false).card - 1
  let w := i.period * i.scale
  have ht := h.tp; have ho := h.wp
  have npos : 0 < (n : ℝ) := by have := h.count; exact_mod_cast (by dsimp [n]; omega : 0 < n)
  have nc : ((c.I false).card : ℝ) = (n : ℝ) + 1 := by
    have := h.count; exact_mod_cast (by dsimp [n]; omega : (c.I false).card = n + 1)
  have sn : (n : ℝ) / i.scale ^ 2 = N676.n i := by
    have cn : ((c.I false).card : ℝ) / i.scale ^ 2 = i.count :=
      (div_eq_iff (pow_ne_zero 2 ht.ne')).mpr h.card
    rw [N676.n, N676.e, ← cn]; field_simp; linarith only [nc]
  have n_id : (n : ℝ) = N676.n i * i.scale ^ 2 := (div_eq_iff (pow_ne_zero 2 ht.ne')).mp sn
  obtain ⟨low, s1, s2⟩ := neighbours
  let X := diskCardX (c.I false) (DiskCell.node false) (c.radius false) (c.logPrefix false)
  have xb (a : ℝ) (ap : 0 < a) : X (w * a) ≤ i.scale ^ 2 * N676.X i a := by
    have vp : 0 < N676.V i a := by
      unfold N676.V; nlinarith only [sq_pos_of_pos ap, bound.m₂.1, mul_nonneg ap.le bound.m₁.1]
    have C := cardinal_scale (t := i.scale) (ω := i.period) (R := a + N676.rad i) npos ht ho vp
      (div_pos pi_pos (spacing_pos false)) low
    unfold X diskCardX DiskCell.logPrefix
    change _ ≤ _
    rw [h.rad, h.diskV_eq, nc, h.period]
    rw [show (n : ℝ) + 1 - 1 = n by ring,
      show w * a + i.period * i.scale * N676.rad i = w * (a + N676.rad i) by dsimp [w]; ring]
    unfold N676.X N676.e
    rw [← sn]
    simpa only [w, mul_assoc] using C
  have rp : 0 < N676.r i := by unfold N676.r N676.e; positivity
  have hi := xb _ rp
  have ou := xb _ (mul_pos (by norm_num : (0 : ℝ) < 37 / 10) rp)
  have mx := max_le_max hi (sub_le_sub_right ou (i.scale ^ 2 * N676.gain i))
  rw [show i.scale ^ 2 * N676.X i ((37 / 10) * N676.r i) - i.scale ^ 2 * N676.gain i =
        i.scale ^ 2 * (N676.X i ((37 / 10) * N676.r i) - N676.gain i) by ring,
      ← mul_max_of_nonneg _ _ (sq_nonneg i.scale)] at mx
  have tail : 2 * ((c.I false).card : ℝ) * c.x ^ 2 = 2 * i.count * i.scale ^ 2 * N676.x i * N676.x i := by
    rw [h.card, h.x]; ring
  unfold DiskCell.hermite; dsimp only
  rw [h.inner, h.outer, h.gain_eq, tail, h.x]
  change max (X (w * N676.r i)) (X (w * ((37 / 10) * N676.r i)) - _) + _ + _ + _ ≤ _
  unfold N676.hermite N676.e
  have e : i.scale ^ 2 * (1 / i.scale) ^ 2 = 1 := by field_simp
  have hs1 : certificateNeighborSum .reciprocal false n ≤ N676.n i * i.scale ^ 2 / 8 + 400 := by
    simpa only [← n_id] using s1
  have hs2 : certificateNeighborSum .reciprocalSquare false n ≤ N676.n i * i.scale ^ 2 / 64 + 400 := by
    simpa only [← n_id] using s2
  have cancel (a : ℝ) : i.scale ^ 2 * ((1 / i.scale) ^ 2 * a) = a := by rw [← mul_assoc, e, one_mul]
  rw [show log (2 * i.count * i.scale ^ 2 * N676.x i * N676.x i) * (1 / i.scale) ^ 2 / N676.x i =
    (1 / i.scale) ^ 2 * (log (2 * i.count * i.scale ^ 2 * N676.x i * N676.x i) / N676.x i) by ring]
  simp only [mul_add, cancel, mul_div_assoc']
  nlinarith only [mx, hs1, hs2, e]


theorem uniform_margins676 {d : ℕ} (lo : 1 ≤ d) (hi : d ≤ degreeCap676) :
    (cell676 d).Margins false := by
  let c := cell676 d
  let i := physicalInput676 d
  have v : Valid676 i := physical676_valid lo hi
  have h : Realization676 c i := realize676 lo hi
  have pos := normalized676_slacks v
  have tp := h.tp; have ts := sq_pos_of_pos tp
  have ⟨co, gr, cm⟩ := h.arithmetic
  have he := h.hermite_le v (physical_neighbours676 _ (scale676_bounds d _ lo hi).1)
  have e : i.scale ^ 2 * (N676.e i) ^ 2 = 1 := by unfold N676.e; field_simp
  have z {a : ℝ} : i.scale ^ 2 * (a * (N676.e i) ^ 2) = a := by
    calc _ = a * (i.scale ^ 2 * (N676.e i) ^ 2) := by ring
      _ = a := by rw [e, mul_one]
  have hh : c.hermite false + log 64 ≤ i.scale ^ 2 * (N676.hermite i + log 64 * (N676.e i) ^ 2) := by
    rw [mul_add, z]; linarith only [he]
  have hz : c.V * log 64 = i.scale ^ 2 * (N676.Z i * log 64 * (N676.e i) ^ 2) := by rw [z, h.Z]
  have hm := max_le_max hh hz.le
  rw [← mul_max_of_nonneg _ _ ts.le] at hm
  have hc_con : c.cost false + c.growth false + log 3 / c.x < c.gain false := by
    have p := mul_pos ts pos.1
    rw [h.gain_eq, gr]; linarith only [p, co]
  have hc_sep : c.cost false + (max (c.hermite false + log 64) (c.V * log 64) + c.common false) +
      log 3 / c.x < c.slope / (c.jetScale + 1 / 1000000 : ℝ) := by
    have den : 0 < 9 + N676.e i / 1000000 := by unfold N676.e; positivity
    have p := (lt_div_iff₀ den).mpr (by linarith only [pos.2] :
      (N676.cost i + N676.error i) * (9 + N676.e i / 1000000) < (slopeFactor676 : ℝ))
    have p' := mul_lt_mul_of_pos_left p ts
    have eqn : (c.slope : ℝ) / (c.jetScale + 1 / 1000000 : ℝ) =
        i.scale ^ 2 * ((slopeFactor676 : ℝ) / (9 + N676.e i / 1000000)) := by
      rw [h.slope, h.jet]; unfold N676.e
      have u : 0 < 9 * i.scale + 1 / 1000000 := by positivity
      have w : 0 < 9 + (1 / i.scale) / 1000000 := by positivity
      field_simp
    rw [eqn, cm]; unfold N676.error at p'; linarith only [co, hm, p']
  have nc : 2 ≤ (c.I false).card := cardinal676 _ (scale676_bounds d _ lo hi).1
  have ok := valid676 d lo hi
  have ⟨dim, ord⟩ := DiskCell.size_bounds_of_valid c ok
  refine ⟨nc, ?_, ?_, hc_con, hc_sep⟩
  · exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  · have n : (2 : ℝ) ≤ (c.I false).card := by exact_mod_cast nc
    rw [Real.le_log_iff_exp_le (by positivity), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have bound : Real.exp 1 * Real.exp 1 ≤ 9 := by
      nlinarith [mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le]
    nlinarith [sq_nonneg (c.x - 10), mul_le_mul_of_nonneg_right n (sq_nonneg c.x)]

def slopeCap676 : ℕ := slopeFactor676 * max (60 ^ 3) (scale676 degreeCap676 + 7)

theorem slopeCap676_val : slopeCap676 = 3412929469 := by
  rw [slopeCap676, scale676_at_cap]; norm_num [slopeFactor676]

theorem pair676 (primes : PrimeEstimate) :
    PeriodPairSeparation degreeCap676 true quarterXi (Real.Gamma (1 / 4)) slopeCap676 := by
  intro F nf α d H dim cap high height
  have lo := Module.finrank_pos.trans_le dim
  have sep := separation_of_cell_margins_direct false (cell676 d) (valid676 d lo cap)
    (uniform_margins676 lo cap) primes F α H dim high height
  apply le_trans _ sep
  apply Real.exp_le_exp.mpr
  have rate : slopeFactor676 * (scale676 d) ^ 3 ≤ slopeCap676 * d := by
    rw [slopeCap676, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (scale676_bounds d _ lo cap).2.2.2
  have rate' : ((cell676 d).slope : ℝ) ≤ (slopeCap676 : ℝ) * d := by exact_mod_cast rate
  change -((slopeCap676 : ℝ) * d * H) ≤ -((cell676 d).slope : ℝ) * H
  nlinarith [mul_le_mul_of_nonneg_right rate' (by linarith : 0 ≤ H)]

theorem quarter_effective_table_free_676
    (p : ℤ) (q : ℕ) (pos : 0 < q)
    (high : 1000000 ≤ rationalLogHeight p q) :
    exp (-(676192086804691384797 : ℝ) * rationalLogHeight p q) <
      |(p : ℝ) / q - Real.Gamma (1 / 4)| := by
  have h := pair676 rosserSchoenfeldPrimeEstimate
  rw [slopeCap676_val] at h
  have sep := separation_from_period_pair_all 58000000000 true quarterXi (Real.Gamma (1 / 4))
    35031503171 3412929469 (by norm_num) root_height_comparison h
  apply concrete_conversion 58000000000 3412929469 3412963599 4 35031503171 _ _ _ _ _ true
    (by decide) (by norm_num) (by norm_num) high (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) quarter_inputs.1.1 quarter_inputs.1.2
    quarter_inputs.2.le (diazAt_all quarterXi) (sep p q pos high)

theorem quarter_exponent_table_free_676 (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q : ℝ) ^ (-((676192086804691384797 : ℝ) + ε)) < |Real.Gamma (1 / 4) - (a : ℝ) / q| := by
  apply eventual_exponent (H₀ := 1000000) quarter_inputs.2 (by norm_num) _ ε he
  intro a q _ pos high
  rw [abs_sub_comm]
  exact quarter_effective_table_free_676 a q pos high


private theorem prove_bounds_676 {x J : ℝ} (hx : |x| < 4) (hJ : 0 ≤ J)
    (eff : ∀ (p : ℤ) (q : ℕ), 0 < q → 1000000 ≤ rationalLogHeight p q →
      exp (-J * rationalLogHeight p q) < |(p : ℝ) / q - x|) :
    (∀ ν : ℝ, J < ν → ∃ Q : ℤ, 2 ≤ Q ∧ ∀ p q : ℤ, Q ≤ q →
      (q : ℝ) ^ (-ν) ≤ |x - (p : ℝ) / q|) ∧
    sSup {ν : ℝ | 0 < ν ∧ Set.Infinite {r : ℚ | 2 ≤ r.den ∧
      0 < |x - (r : ℝ)| ∧ |x - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} ≤ J ∧
    (∀ p q : ℤ, 0 < q →
      let h := Real.log (max |(p : ℝ)| (q : ℝ))
      10 ^ 6 ≤ h → Real.exp (-J * h) < |x - (p : ℝ) / q|) := by
  have eventual (ν : ℝ) (hν : J < ν) : ∃ Q : ℤ, 2 ≤ Q ∧ ∀ p q : ℤ, Q ≤ q →
      (q : ℝ) ^ (-ν) ≤ |x - (p : ℝ) / q| := by
    let ε := ν - J
    have he : 0 < ε := sub_pos.mpr hν
    let L := max 1000000 (J * log 5 / ε)
    obtain ⟨N, hN⟩ := exists_nat_gt (exp L)
    refine ⟨(N : ℤ) + 2, by omega, ?_⟩
    intro p q hq
    lift q to ℕ using (by omega : 0 ≤ q)
    have pos : 1 < q := by omega
    have hlog : L < log (q : ℝ) := by
      rw [← exp_lt_exp, Real.exp_log (by exact_mod_cast (by omega : 0 < q))]
      exact hN.trans_le (by exact_mod_cast (by omega : N ≤ q))
    have loss := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hlog)
    have h := height_to_denominator x hx 1000000 J ε hJ he p q pos
      ((le_max_left _ _).trans hlog.le) (by linarith only [loss]) (by
        rw [abs_sub_comm]; exact eff p q (by omega))
    simpa [ε] using h.le
  refine ⟨eventual, ?_, ?_⟩
  · let S := {ν : ℝ | 0 < ν ∧ Set.Infinite {r : ℚ | 2 ≤ r.den ∧
        0 < |x - (r : ℝ)| ∧ |x - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}}
    change sSup S ≤ J
    rcases S.eq_empty_or_nonempty with hs | hs
    · simpa [hs] using hJ
    apply csSup_le hs
    intro ν hν
    obtain ⟨hp, hi⟩ := hν
    have hp' : 0 < ν := hp
    by_contra! hlt
    obtain ⟨Q, hQ, hbound⟩ := eventual ν hlt
    let box := (Set.Icc (-5 * Q) (5 * Q) : Set ℤ) ×ˢ (Set.Icc (0 : ℕ) Q.toNat)
    have fin : box.Finite := (Set.finite_Icc ..).prod (Set.finite_Icc ..)
    apply hi
    apply (fin.image (fun v : ℤ × ℕ ↦ (v.1 : ℚ) / v.2)).subset
    rintro r ⟨hd, _, good⟩
    have hc := Rat.cast_def (K := ℝ) r
    have dq : (r.den : ℤ) < Q := by
      by_contra! h
      have bad := hbound r.num r.den h
      rw [Int.cast_natCast, ← hc] at bad
      exact good.not_ge bad
    have dp : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    have er : |x - (r : ℝ)| ≤ 1 := good.le.trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ r.den))
        (neg_nonpos.mpr hp'.le))
    have nr : |(r : ℝ)| < 5 := by
      have tri := abs_sub_le (r : ℝ) x 0
      rw [sub_zero, sub_zero, abs_sub_comm] at tri
      linarith
    rw [hc, abs_div, abs_of_pos dp, div_lt_iff₀ dp] at nr
    have ni : |r.num| < 5 * (r.den : ℤ) := by exact_mod_cast nr
    refine ⟨(r.num, r.den), ⟨?_, by exact ⟨Nat.zero_le _, by omega⟩⟩, Rat.num_div_den r⟩
    change -5 * Q ≤ r.num ∧ r.num ≤ 5 * Q
    have := abs_lt.mp ni
    omega
  · intro p q hq
    lift q to ℕ using hq.le
    simp only [Int.cast_natCast]
    rw [abs_sub_comm]
    intro high
    exact eff p q (by omega) (by norm_num [rationalLogHeight] at high ⊢; exact high)

theorem quarter_main_676 :
    (∀ ν : ℝ, 676192086804691384797 < ν → ∃ Q : ℤ, 2 ≤ Q ∧ ∀ p q : ℤ, Q ≤ q →
      (q : ℝ) ^ (-ν) ≤ |Real.Gamma (1 / 4) - (p : ℝ) / q|) ∧
    sSup {ν : ℝ | 0 < ν ∧ Set.Infinite {r : ℚ | 2 ≤ r.den ∧
      0 < |Real.Gamma (1 / 4) - (r : ℝ)| ∧
      |Real.Gamma (1 / 4) - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} ≤ 676192086804691384797 ∧
    (∀ p q : ℤ, 0 < q →
      let h := Real.log (max |(p : ℝ)| (q : ℝ))
      10 ^ 6 ≤ h →
        Real.exp (-676192086804691384797 * h) < |Real.Gamma (1 / 4) - (p : ℝ) / q|) :=
  prove_bounds_676 quarter_inputs.2 (by norm_num) quarter_effective_table_free_676

end GammaMeasure.Quarter676
