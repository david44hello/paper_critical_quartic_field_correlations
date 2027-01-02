-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Explicit periodic cubic lattice `ϕ⁴₃` Gibbs measure foundations

Proves fundamental properties directly for the explicit periodic lattice measure
`latticeGibbsMeasure n halfL lam b` (zero extra assumptions):
1. Partition function finiteness/positivity and `IsProbabilityMeasure`.
2. Polynomial integrability (`MemLp` of all powers of `φ x` and `latticeSmear`).
3. Sign symmetry `φ ↦ -φ` (zero mean) and periodic translation invariance `x ↦ x + z`.
4. Reduction of Zhao's raw squared-site tree bound (`tree_upper_raw`) to `12λ a³ ∑ F₁F₂F₃F₄`
   using `Goel261KInputs.paired_upper`.
5. Two-shift derivation of `E_b[exp(A |Q_a|)] ≤ C` from the compact log-derivative bound in [G].
6. Opposite-layer coordinate reflection positivity on `Λ_{n, halfL}`.
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Model
open MeasureTheory Set
open scoped BigOperators

/-- Intermediate estimates in the cell convention, constructed in SiteAverage. -/
structure ZhaoInputs (S : Phi4Data) where
  c_Z : ℝ
  C_Z : ℝ
  hc_Z : 0 < c_Z
  hC_Z : 0 < C_Z
  /-- Cell-filled form of [Z, Proposition 2, (3.3)], with adjusted constants. `G_a(x) ≍ A_a(|x|_∞ ∨ a)` and `A_a(r) ≍ r⁻¹` for `a ≤ r ≤ 1`. -/
  comp : ∀ (n : ℕ), 1 ≤ n →
    (∀ x : E3,
      c_Z * S.A_a n (max (supNorm x) (mesh n)) ≤ S.G_a_cell n x ∧
      S.G_a_cell n x ≤ C_Z * S.A_a n (max (supNorm x) (mesh n))) ∧
    (∀ r : ℝ, mesh n ≤ r → r ≤ 1 →
      c_Z * r⁻¹ ≤ S.A_a n r ∧ S.A_a n r ≤ C_Z * r⁻¹)
  /-- Cell-filled form of [Z, Proposition 2, (3.3)], with adjusted constants. `c_Z (R/s) ≤ A_a(s)/A_a(R) ≤ C_Z (R/s)^{3/2}` for `a ≤ s ≤ R`. -/
  rough : ∀ (n : ℕ), 1 ≤ n → ∀ (s R : ℝ), mesh n ≤ s → s ≤ R →
    0 < S.A_a n R ∧
    c_Z * (R / s) ≤ S.A_a n s / S.A_a n R ∧
    S.A_a n s / S.A_a n R ≤ C_Z * (R / s) ^ ((3 : ℝ) / 2)
  /-- Cell-filled form of [Z, Proposition 2, (3.4)], with adjusted constants. `∫_{Q_R} G_a² + (12λ)⁻¹ ≤ C_Z R³ A_a(R)²` for `R ≥ 1`. -/
  bubble : ∀ (n : ℕ), 1 ≤ n → ∀ (R : ℝ), 1 ≤ R →
    (∫ x in cube R, (S.G_a_cell n x) ^ 2) + (12 * S.lam)⁻¹ ≤
      C_Z * R ^ 3 * (S.A_a n R) ^ 2
  /-- Zhao (3.12) & following paragraph: periodic torus comparison for large even `L = 2(halfL+1)`
  and sufficiently fine mesh `n ≥ n₀(halfL)`. -/
  torus_comp : ∃ halfL₀ : ℕ, ∀ (halfL : ℕ), halfL₀ ≤ halfL →
    let L : ℝ := (evenSide halfL : ℝ)
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      (∀ x : LatSite n halfL, 0 ≤ S.S_lat n halfL x) ∧
      (∀ x : E3, supNorm x ≤ L / 10 →
        |S.S_cell n halfL x - S.G_a_cell n x| ≤ C_Z * S.A_a n L) ∧
      (∀ x : E3, supNorm x < L / 2 → L / 10 < supNorm x →
        S.S_cell n halfL x ≤ C_Z * S.A_a n L)
  /-- Zhao (B.2) in raw squared-site form:
  `D ≤ 12λ · a³ ∑_x F₁(x) F₂(x) · (1/2) Cov(φ(x)², Z₃ Z₄)`. -/
  tree_upper_raw : ∀ (n halfL : ℕ), 1 ≤ n →
    ∀ h₁ h₂ h₃ h₄ : LatSite n halfL → ℝ,
      (∀ x, 0 ≤ h₁ x) → (∀ x, 0 ≤ h₂ x) → (∀ x, 0 ≤ h₃ x) → (∀ x, 0 ≤ h₄ x) →
      let μ := latticeGibbsMeasure n halfL S.lam (S.b_c n)
      let F (h : LatSite n halfL → ℝ) := latticeConv n halfL (S.S_lat n halfL) h
      let Z (h : LatSite n halfL → ℝ) (φ : LatSite n halfL → ℝ) :=
        (mesh n) ^ 3 * ∑ y : LatSite n halfL, h y * φ y
      let halfCovSq (x : LatSite n halfL) :=
        (1 / 2 : ℝ) * ((∫ φ, (φ x) ^ 2 * Z h₃ φ * Z h₄ φ ∂μ) -
          (∫ φ, (φ x) ^ 2 ∂μ) * (∫ φ, Z h₃ φ * Z h₄ φ ∂μ))
      latticeNegHalfCum4 n halfL S.lam (S.b_c n) h₁ h₂ h₃ h₄ ≤
        12 * S.lam * (mesh n) ^ 3 * ∑ x : LatSite n halfL, F h₁ x * F h₂ x * halfCovSq x

end Phi4Critical.Model

namespace Phi4Critical.Proofs.LatticeBasics

open Filter MeasureTheory Set Phi4Critical.Model
open scoped Topology BigOperators

lemma mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

private lemma integrable_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (Eventually.of_forall fun x => by simp [Finset.sum_insert ha])

private lemma integral_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ => Real.exp (-α * |t|)) volume := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-α * t)) (Ioi 0) volume := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (show -α < 0 by linarith) 0
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (α * t)) (Iic 0) volume :=
    integrableOn_exp_mul_Iic hα 0
  have h1' : IntegrableOn (fun t : ℝ => Real.exp (-α * |t|)) (Ioi 0) volume := by
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [abs_of_pos ht]
  have h2' : IntegrableOn (fun t : ℝ => Real.exp (-α * |t|)) (Iic 0) volume := by
    refine h2.congr_fun (fun t ht => ?_) measurableSet_Iic
    rw [abs_of_nonpos ht]; ring_nf
  have hunion : Iic (0 : ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact h2'.union h1'

private lemma quartic_lower_bound {lam b c_quad : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (lam / 2) * |t| - (lam / 2 + (b + c_quad) ^ 2 / (2 * lam)) ≤
      lam * t ^ 4 + ((b + c_quad) / 2) * t ^ 2 := by
  have hsq : 0 ≤ (lam / 2) * (t ^ 2 + (b + c_quad) / (2 * lam)) ^ 2 := by positivity
  have h4 : |t| - 1 ≤ t ^ 4 := by
    rcases le_total |t| 1 with h | h
    · have : 0 ≤ t ^ 4 := by positivity
      linarith
    · have hsq1 : |t| ≤ |t| ^ 2 := by nlinarith
      have hsq2 : |t| ^ 2 ≤ |t| ^ 4 := by nlinarith
      have habs4 : |t| ^ 4 = t ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      linarith
  have hsplit : lam * t ^ 4 + ((b + c_quad) / 2) * t ^ 2 =
      (lam / 2) * t ^ 4 + ((lam / 2) * (t ^ 2 + (b + c_quad) / (2 * lam)) ^ 2 -
        (b + c_quad) ^ 2 / (8 * lam)) := by
    field_simp; ring
  have h8 : (b + c_quad) ^ 2 / (8 * lam) ≤ (b + c_quad) ^ 2 / (2 * lam) := by
    have hnn : 0 ≤ (b + c_quad) ^ 2 := sq_nonneg _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  nlinarith

private lemma latticeAction_continuous (n halfL : ℕ) (lam b : ℝ) :
    Continuous (latticeAction n halfL lam b) := by
  unfold latticeAction
  fun_prop

private lemma latticeAction_lower_bound (n halfL : ℕ) (lam b c_quad : ℝ) (hlam : 0 < lam)
    (φ : LatSite n halfL → ℝ) :
    (∑ x : LatSite n halfL, ((mesh n) ^ 3 * (lam / 2)) * |φ x|) -
      (Fintype.card (LatSite n halfL) : ℝ) *
        ((mesh n) ^ 3 * (lam / 2 + (b + c_quad) ^ 2 / (2 * lam))) ≤
      latticeAction n halfL lam b φ + (c_quad / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2 := by
  have ha : 0 < mesh n := mesh_pos n
  have ha3 : 0 < (mesh n) ^ 3 := pow_pos ha 3
  have hgrad : 0 ≤ (mesh n / 2) * ∑ x : LatSite n halfL, ∑ j : Fin 3,
      (φ (siteStep n halfL x j) - φ x) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsum_eq :
      (mesh n) ^ 3 * ∑ x : LatSite n halfL, (lam * (φ x) ^ 4 + (b / 2) * (φ x) ^ 2) +
        (c_quad / 2) * (mesh n) ^ 3 * ∑ x : LatSite n halfL, (φ x) ^ 2 =
      ∑ x : LatSite n halfL, (mesh n) ^ 3 * (lam * (φ x) ^ 4 + ((b + c_quad) / 2) * (φ x) ^ 2) := by
    rw [Finset.mul_sum, show (c_quad / 2) * (mesh n) ^ 3 = (mesh n) ^ 3 * (c_quad / 2) by ring,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hpt : ∀ x : LatSite n halfL,
      (mesh n) ^ 3 * (lam / 2) * |φ x| -
        (mesh n) ^ 3 * (lam / 2 + (b + c_quad) ^ 2 / (2 * lam)) ≤
      (mesh n) ^ 3 * (lam * (φ x) ^ 4 + ((b + c_quad) / 2) * (φ x) ^ 2) := fun x => by
    have hq := quartic_lower_bound (b := b) (c_quad := c_quad) hlam (φ x)
    have := mul_le_mul_of_nonneg_left hq ha3.le
    linarith
  have htot := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpt x
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
  unfold latticeAction
  linarith

private lemma integrable_exp_neg_latticeAction_quad (n halfL : ℕ) (lam b c_quad : ℝ)
    (hlam : 0 < lam) :
    Integrable
      (fun φ : LatSite n halfL → ℝ =>
        Real.exp (-(latticeAction n halfL lam b φ +
          (c_quad / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2))) volume := by
  have ha : 0 < mesh n := mesh_pos n
  let α : ℝ := (mesh n) ^ 3 * (lam / 2)
  have hα : 0 < α := by positivity
  let C : ℝ := (Fintype.card (LatSite n halfL) : ℝ) *
    ((mesh n) ^ 3 * (lam / 2 + (b + c_quad) ^ 2 / (2 * lam)))
  have hprod : Integrable (fun φ : LatSite n halfL → ℝ => ∏ x, Real.exp (-α * |φ x|)) volume :=
    Integrable.fintype_prod fun _ => integrable_exp_neg_mul_abs hα
  refine (hprod.const_mul (Real.exp C)).mono' ?_ ?_
  · have hcont : Continuous (fun φ : LatSite n halfL → ℝ =>
        Real.exp (-(latticeAction n halfL lam b φ +
          (c_quad / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2))) := by
      have := latticeAction_continuous n halfL lam b
      fun_prop
    exact hcont.aestronglyMeasurable
  · refine Eventually.of_forall fun φ => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hlb := latticeAction_lower_bound n halfL lam b c_quad hlam φ
    have hle : -(latticeAction n halfL lam b φ +
        (c_quad / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2) ≤
        C + ∑ x : LatSite n halfL, (-α * |φ x|) := by
      simp only [neg_mul, Finset.sum_neg_distrib]
      dsimp only [α, C]
      linarith
    calc Real.exp (-(latticeAction n halfL lam b φ +
            (c_quad / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2))
        ≤ Real.exp (C + ∑ x : LatSite n halfL, (-α * |φ x|)) := Real.exp_le_exp.mpr hle
      _ = Real.exp C * ∏ x : LatSite n halfL, Real.exp (-α * |φ x|) := by
          rw [Real.exp_add, Real.exp_sum]

/-- For `λ > 0`, the periodic lattice partition function `Z_{a,L,λ,b}` is strictly positive
and finite. -/
theorem latticePartition_pos_and_ne_top (n halfL : ℕ) (lam b : ℝ) (hlam : 0 < lam) :
    0 < latticePartition n halfL lam b ∧ latticePartition n halfL lam b ≠ ⊤ := by
  have hint : Integrable (fun φ : LatSite n halfL → ℝ => Real.exp (-latticeAction n halfL lam b φ))
      volume := by
    simpa using integrable_exp_neg_latticeAction_quad n halfL lam b 0 hlam
  constructor
  · unfold latticePartition latticeWeight
    let box : Set (LatSite n halfL → ℝ) := Set.univ.pi (fun _ => Icc (-1 : ℝ) 1)
    have hbox_compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
    have hbox_vol : 0 < volume box := by
      change 0 < Measure.pi (fun _ : LatSite n halfL => (volume : Measure ℝ))
        (Set.univ.pi fun _ => Icc (-1 : ℝ) 1)
      rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro _ _
      rw [Real.volume_Icc]
      norm_num
    have hcont : Continuous (fun φ : LatSite n halfL → ℝ => Real.exp (-latticeAction n halfL lam b φ)) :=
      Real.continuous_exp.comp (latticeAction_continuous n halfL lam b).neg
    have hne : box.Nonempty := ⟨0, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
    obtain ⟨φ₀, _, hmin⟩ := hbox_compact.exists_isMinOn hne hcont.continuousOn
    have hm_pos : 0 < ENNReal.ofReal (Real.exp (-latticeAction n halfL lam b φ₀)) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hle : ENNReal.ofReal (Real.exp (-latticeAction n halfL lam b φ₀)) * volume box ≤
        ∫⁻ φ, ENNReal.ofReal (Real.exp (-latticeAction n halfL lam b φ)) := by
      calc ENNReal.ofReal (Real.exp (-latticeAction n halfL lam b φ₀)) * volume box
          = ∫⁻ _ in box, ENNReal.ofReal (Real.exp (-latticeAction n halfL lam b φ₀)) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ φ in box, ENNReal.ofReal (Real.exp (-latticeAction n halfL lam b φ)) :=
            setLIntegral_mono' (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
              fun φ hφ => ENNReal.ofReal_le_ofReal (hmin hφ)
        _ ≤ ∫⁻ φ, ENNReal.ofReal (Real.exp (-latticeAction n halfL lam b φ)) :=
            setLIntegral_le_lintegral _ _
    exact lt_of_lt_of_le (ENNReal.mul_pos hm_pos.ne' hbox_vol.ne') hle
  · unfold latticePartition latticeWeight
    have hfin := hint.hasFiniteIntegral
    have heq : (∫⁻ φ, ENNReal.ofReal (Real.exp (-latticeAction n halfL lam b φ))) =
        ∫⁻ φ, ‖Real.exp (-latticeAction n halfL lam b φ)‖ₑ := by
      refine lintegral_congr fun φ => ?_
      rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    rw [heq]
    exact hfin.ne

/-- For `λ > 0`, `latticeGibbsMeasure n halfL lam b` is a probability measure. -/
theorem latticeGibbsMeasure_isProbabilityMeasure (n halfL : ℕ) (lam b : ℝ) (hlam : 0 < lam) :
    IsProbabilityMeasure (latticeGibbsMeasure n halfL lam b) := by
  obtain ⟨hpos, htop⟩ := latticePartition_pos_and_ne_top n halfL lam b hlam
  refine ⟨?_⟩
  simp only [latticeGibbsMeasure, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel hpos.ne' htop

private lemma integrable_gibbs_of_integrable_mul_weight (n halfL : ℕ) (lam b : ℝ) (hlam : 0 < lam)
    {f : (LatSite n halfL → ℝ) → ℝ}
    (hfw : Integrable (fun φ => f φ * Real.exp (-latticeAction n halfL lam b φ)) volume) :
    Integrable f (latticeGibbsMeasure n halfL lam b) := by
  obtain ⟨hpos, _⟩ := latticePartition_pos_and_ne_top n halfL lam b hlam
  have hw_meas : Measurable (latticeWeight n halfL lam b) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp (latticeAction_continuous n halfL lam b).neg).measurable)
  have hwd : Integrable f (volume.withDensity (latticeWeight n halfL lam b)) := by
    rw [integrable_withDensity_iff_integrable_smul₀' hw_meas.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine hfw.congr (Eventually.of_forall fun φ => ?_)
    simp [latticeWeight, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
  unfold latticeGibbsMeasure
  exact hwd.smul_measure (ENNReal.inv_ne_top.mpr hpos.ne')

/-- Every coordinate power `φ ↦ (φ x)^k` is integrable under `latticeGibbsMeasure` for `λ > 0`. -/
theorem latticeGibbsMeasure_integrable_pow_coord (n halfL : ℕ) (lam b : ℝ) (hlam : 0 < lam)
    (k : ℕ) (x : LatSite n halfL) :
    Integrable (fun φ : LatSite n halfL → ℝ => (φ x) ^ k)
      (latticeGibbsMeasure n halfL lam b) := by
  apply integrable_gibbs_of_integrable_mul_weight n halfL lam b hlam
  have ha : 0 < mesh n := mesh_pos n
  have hdom := integrable_exp_neg_latticeAction_quad n halfL lam b (-1) hlam
  have hpt_bound : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |t| ^ k ≤ M * Real.exp (((mesh n) ^ 3 / 2) * t ^ 2) := by
    let δ : ℝ := (mesh n) ^ 3 / 2
    have hδ : 0 < δ := by positivity
    refine ⟨1 + (Nat.factorial k : ℝ) / δ ^ k, by positivity, fun t => ?_⟩
    have hexp_ge : 1 ≤ Real.exp (δ * t ^ 2) := Real.one_le_exp (by positivity)
    have hpow_le : (δ * t ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (δ * t ^ 2) :=
      Real.pow_div_factorial_le_exp (δ * t ^ 2) (by positivity) k
    have htk : (t ^ 2) ^ k ≤ ((Nat.factorial k : ℝ) / δ ^ k) * Real.exp (δ * t ^ 2) := by
      rw [mul_pow] at hpow_le
      have h1 := mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg (Nat.factorial k))
      have hfact : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h2 : δ ^ k * (t ^ 2) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (δ * t ^ 2) := by
        have : (Nat.factorial k : ℝ) * (δ ^ k * (t ^ 2) ^ k / (Nat.factorial k : ℝ)) =
            δ ^ k * (t ^ 2) ^ k := by field_simp
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ k)]
      linarith
    have habs_le : |t| ^ k ≤ 1 + (t ^ 2) ^ k := by
      rcases le_total |t| 1 with h | h
      · have : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) h
        have : 0 ≤ (t ^ 2) ^ k := by positivity
        linarith
      · have h1 : |t| ≤ t ^ 2 := by
          have : |t| ^ 2 = t ^ 2 := sq_abs t
          nlinarith
        have h2 : |t| ^ k ≤ (t ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg t) h1 k
        linarith
    nlinarith
  obtain ⟨M, hM, hMb⟩ := hpt_bound
  refine (hdom.const_mul M).mono' ?_ ?_
  · have := latticeAction_continuous n halfL lam b
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  · refine Eventually.of_forall fun φ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have hsum_ge : (φ x) ^ 2 ≤ ∑ y : LatSite n halfL, (φ y) ^ 2 :=
      Finset.single_le_sum (fun y _ => sq_nonneg (φ y)) (Finset.mem_univ x)
    have hexp_le : Real.exp (((mesh n) ^ 3 / 2) * (φ x) ^ 2) *
        Real.exp (-latticeAction n halfL lam b φ) ≤
        Real.exp (-(latticeAction n halfL lam b φ +
          ((-1 : ℝ) / 2) * (mesh n) ^ 3 * ∑ y : LatSite n halfL, (φ y) ^ 2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha3 : 0 ≤ (mesh n) ^ 3 := by positivity
      nlinarith
    calc |φ x| ^ k * Real.exp (-latticeAction n halfL lam b φ)
        ≤ (M * Real.exp (((mesh n) ^ 3 / 2) * (φ x) ^ 2)) *
            Real.exp (-latticeAction n halfL lam b φ) :=
          mul_le_mul_of_nonneg_right (hMb (φ x)) (Real.exp_pos _).le
      _ = M * (Real.exp (((mesh n) ^ 3 / 2) * (φ x) ^ 2) *
            Real.exp (-latticeAction n halfL lam b φ)) := by ring
      _ ≤ M * Real.exp (-(latticeAction n halfL lam b φ +
            ((-1 : ℝ) / 2) * (mesh n) ^ 3 * ∑ y : LatSite n halfL, (φ y) ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_le hM.le

/-- Every finite product of smeared lattice weights is integrable under `latticeGibbsMeasure`. -/
theorem latticeGibbsMeasure_integrable_smear_prod (n halfL : ℕ) (lam b : ℝ) (hlam : 0 < lam)
    {m : ℕ} (h : Fin m → LatSite n halfL → ℝ) :
    Integrable
      (fun φ : LatSite n halfL → ℝ =>
        ∏ i : Fin m, ((mesh n) ^ 3 * ∑ x : LatSite n halfL, h i x * φ x))
      (latticeGibbsMeasure n halfL lam b) := by
  have hprob : IsProbabilityMeasure (latticeGibbsMeasure n halfL lam b) :=
    latticeGibbsMeasure_isProbabilityMeasure n halfL lam b hlam
  have ha : 0 < mesh n := mesh_pos n
  let M : ℝ := ∑ i : Fin m, ∑ x : LatSite n halfL, (mesh n) ^ 3 * |h i x|
  have hM : 0 ≤ M :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  let Kcard : ℝ := (Fintype.card (LatSite n halfL) : ℝ) + 1
  have hKcard : 0 < Kcard := by positivity
  let C : ℝ := ((M + 1) * Kcard) ^ m
  have hdom : Integrable (fun φ : LatSite n halfL → ℝ =>
      C * (1 + ∑ x : LatSite n halfL, |φ x| ^ m)) (latticeGibbsMeasure n halfL lam b) := by
    refine ((integrable_const (1 : ℝ)).add ?_).const_mul C
    refine integrable_sum fun x _ => ?_
    have hk := latticeGibbsMeasure_integrable_pow_coord n halfL lam b hlam m x
    refine hk.norm.congr (Eventually.of_forall fun φ => ?_)
    simp [Real.norm_eq_abs, abs_pow]
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine Eventually.of_forall fun φ => ?_
  rw [Real.norm_eq_abs, Finset.abs_prod]
  let S_max : ℝ := 1 + ∑ x : LatSite n halfL, |φ x|
  have hS_max_pos : 0 < S_max := by
    have : 0 ≤ ∑ x : LatSite n halfL, |φ x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  -- Find maximum coordinate norm (or bound via max over univ)
  have hR_le : ∃ B : ℝ, 1 ≤ B ∧ (∀ x, |φ x| ≤ B) ∧ B ^ m ≤ 1 + ∑ x : LatSite n halfL, |φ x| ^ m := by
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ (fun x => |φ x|) Finset.univ_nonempty
    refine ⟨max 1 |φ x₀|, le_max_left _ _, fun x => le_trans (hx₀ x (Finset.mem_univ x)) (le_max_right _ _), ?_⟩
    rcases le_total 1 |φ x₀| with h1 | h1
    · rw [max_eq_right h1]
      have hx0_le : |φ x₀| ^ m ≤ ∑ x : LatSite n halfL, |φ x| ^ m :=
        Finset.single_le_sum (f := fun y => |φ y| ^ m)
          (fun y _ => pow_nonneg (abs_nonneg _) m) (Finset.mem_univ x₀)
      linarith
    · rw [max_eq_left h1, one_pow]
      have : 0 ≤ ∑ x : LatSite n halfL, |φ x| ^ m :=
        Finset.sum_nonneg fun y _ => pow_nonneg (abs_nonneg _) m
      linarith
  obtain ⟨B, hB1, hBx, hBm⟩ := hR_le
  have hfactor : ∀ i : Fin m,
      |(mesh n) ^ 3 * ∑ x : LatSite n halfL, h i x * φ x| ≤ (M + 1) * Kcard * B := by
    intro i
    rw [abs_mul, abs_of_pos (pow_pos ha 3)]
    have h1 : |∑ x : LatSite n halfL, h i x * φ x| ≤
        ∑ x : LatSite n halfL, |h i x| * |φ x| := by
      simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun x => h i x * φ x) Finset.univ
    have h2 : (mesh n) ^ 3 * ∑ x : LatSite n halfL, |h i x| * |φ x| ≤
        (∑ x : LatSite n halfL, (mesh n) ^ 3 * |h i x|) * B := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      have hnn : 0 ≤ (mesh n) ^ 3 * |h i x| := by positivity
      have := mul_le_mul_of_nonneg_left (hBx x) hnn
      linarith
    have hMi : ∑ x : LatSite n halfL, (mesh n) ^ 3 * |h i x| ≤ M + 1 := by
      have : ∑ x : LatSite n halfL, (mesh n) ^ 3 * |h i x| ≤ M :=
        Finset.single_le_sum (f := fun j => ∑ x : LatSite n halfL, (mesh n) ^ 3 * |h j x|)
          (fun j _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)
      linarith
    have hKge1 : 1 ≤ Kcard := by
      dsimp only [Kcard]
      have : (0 : ℝ) ≤ (Fintype.card (LatSite n halfL) : ℝ) := Nat.cast_nonneg _
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (pow_pos ha 3).le
    have h4 : (∑ x : LatSite n halfL, (mesh n) ^ 3 * |h i x|) * B ≤ (M + 1) * Kcard * B := by
      have h5 : M + 1 ≤ (M + 1) * Kcard := le_mul_of_one_le_right (by linarith) hKge1
      exact mul_le_mul_of_nonneg_right (hMi.trans h5) (by linarith)
    exact (h3.trans h2).trans h4
  have hprod_bound : ∀ s : Finset (Fin m),
      ∏ i ∈ s, |(mesh n) ^ 3 * ∑ x : LatSite n halfL, h i x * φ x| ≤
      ∏ _ ∈ s, ((M + 1) * Kcard * B) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfactor a) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  calc ∏ i : Fin m, |(mesh n) ^ 3 * ∑ x : LatSite n halfL, h i x * φ x|
      ≤ ∏ _ : Fin m, ((M + 1) * Kcard * B) := hprod_bound Finset.univ
    _ = ((M + 1) * Kcard * B) ^ m := by simp
    _ = C * B ^ m := by dsimp [C]; rw [mul_pow]
    _ ≤ C * (1 + ∑ x : LatSite n halfL, |φ x| ^ m) :=
        mul_le_mul_of_nonneg_left hBm (by dsimp [C]; positivity)

/-- Sign flip `φ ↦ -φ` preserves `latticeAction` and hence `latticeGibbsMeasure`. -/
theorem latticeGibbsMeasure_neg_preserve (n halfL : ℕ) (lam b : ℝ) :
    (latticeGibbsMeasure n halfL lam b).map (fun φ : LatSite n halfL → ℝ => -φ) =
      latticeGibbsMeasure n halfL lam b := by
  have hact : ∀ φ : LatSite n halfL → ℝ,
      latticeAction n halfL lam b (-φ) = latticeAction n halfL lam b φ := by
    intro φ
    unfold latticeAction
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.neg_apply]; ring
    · congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Pi.neg_apply]; ring
  have hw : ∀ φ, latticeWeight n halfL lam b (-φ) = latticeWeight n halfL lam b φ := fun φ => by
    simp [latticeWeight, hact φ]
  have hmp : MeasurePreserving (fun φ : LatSite n halfL → ℝ => -φ) volume volume :=
    Measure.measurePreserving_neg volume
  unfold latticeGibbsMeasure
  rw [Measure.map_smul]
  · congr 1
    ext s hs
    rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
      withDensity_apply _ hs]
    have hpre : ∫⁻ φ in (fun φ : LatSite n halfL → ℝ => -φ) ⁻¹' s, latticeWeight n halfL lam b φ =
        ∫⁻ φ in s, latticeWeight n halfL lam b (-φ) := by
      have h1 := hmp.setLIntegral_comp_preimage_emb
        (MeasurableEquiv.neg (LatSite n halfL → ℝ)).measurableEmbedding
        (fun φ => latticeWeight n halfL lam b (-φ)) s
      simpa only [neg_neg] using h1
    rw [hpre]
    exact setLIntegral_congr_fun hs fun φ _ => hw φ
  · exact measurable_neg.aemeasurable

/-- Every linear smear has mean zero under `latticeGibbsMeasure` (`λ > 0`). -/
theorem latticeGibbsMeasure_mean_zero (n halfL : ℕ) (lam b : ℝ) (hlam : 0 < lam)
    (h : LatSite n halfL → ℝ) :
    ∫ φ : LatSite n halfL → ℝ, ((mesh n) ^ 3 * ∑ x : LatSite n halfL, h x * φ x)
      ∂(latticeGibbsMeasure n halfL lam b) = 0 := by
  set μ := latticeGibbsMeasure n halfL lam b
  set Z : (LatSite n halfL → ℝ) → ℝ := fun φ => (mesh n) ^ 3 * ∑ x, h x * φ x
  have hneg : μ.map (fun φ => -φ) = μ := latticeGibbsMeasure_neg_preserve n halfL lam b
  have hZmeas : AEStronglyMeasurable Z μ := (show Continuous Z by fun_prop).aestronglyMeasurable
  have hI : ∫ φ, Z φ ∂μ = ∫ φ, Z (-φ) ∂μ := by
    conv_lhs => rw [← hneg]
    exact integral_map measurable_neg.aemeasurable (by rwa [hneg])
  have hZneg : ∀ φ, Z (-φ) = -Z φ := fun φ => by
    simp [Z, Finset.sum_neg_distrib]
  simp_rw [hZneg, integral_neg] at hI
  linarith

/-- Periodic translation `x ↦ x + z` preserves `latticeAction` and `latticeGibbsMeasure`. -/
theorem latticeGibbsMeasure_translate_preserve (n halfL : ℕ) (lam b : ℝ) (z : LatSite n halfL) :
    (latticeGibbsMeasure n halfL lam b).map
        (fun φ : LatSite n halfL → ℝ => fun x => φ (x + z)) =
      latticeGibbsMeasure n halfL lam b := by
  let e : LatSite n halfL ≃ LatSite n halfL := Equiv.addRight z
  have hstep : ∀ x j, siteStep n halfL (e x) j = e (siteStep n halfL x j) := by
    intro x j; ext i
    by_cases hij : i = j
    · subst hij; simp [siteStep, e]; ring
    · simp [siteStep, e, hij]
  have hact : ∀ φ : LatSite n halfL → ℝ,
      latticeAction n halfL lam b (fun x => φ (x + z)) = latticeAction n halfL lam b φ := by
    intro φ
    unfold latticeAction
    congr 1
    · congr 1
      have : (∑ x : LatSite n halfL, ∑ j : Fin 3, (φ (siteStep n halfL x j + z) - φ (x + z)) ^ 2) =
          ∑ x : LatSite n halfL, ∑ j : Fin 3, (φ (siteStep n halfL (e x) j) - φ (e x)) ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hstep x j]; rfl
      rw [this]
      exact Equiv.sum_comp e (fun y => ∑ j : Fin 3, (φ (siteStep n halfL y j) - φ y) ^ 2)
    · congr 1
      exact Equiv.sum_comp e (fun y => lam * (φ y) ^ 4 + (b / 2) * (φ y) ^ 2)
  have hw : ∀ φ, latticeWeight n halfL lam b (fun x => φ (x + z)) =
      latticeWeight n halfL lam b φ := fun φ => by simp [latticeWeight, hact φ]
  let T : (LatSite n halfL → ℝ) ≃ᵐ (LatSite n halfL → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm
  have hT_apply : ∀ φ x, T φ x = φ (x + z) := fun φ x => by
    simp [T, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]
  have hmp : MeasurePreserving T volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => volume) e.symm
  have hfun_eq : (fun φ : LatSite n halfL → ℝ => fun x => φ (x + z)) = T := by
    funext φ x; exact (hT_apply φ x).symm
  rw [hfun_eq]
  unfold latticeGibbsMeasure
  rw [Measure.map_smul]
  · congr 1
    ext s hs
    rw [Measure.map_apply T.measurable hs, withDensity_apply _ (T.measurable hs),
      withDensity_apply _ hs]
    have hpre : ∫⁻ φ in T ⁻¹' s, latticeWeight n halfL lam b φ =
        ∫⁻ φ in s, latticeWeight n halfL lam b (T.symm φ) := by
      have h1 := hmp.setLIntegral_comp_preimage_emb T.measurableEmbedding
        (fun φ => latticeWeight n halfL lam b (T.symm φ)) s
      simpa only [MeasurableEquiv.symm_apply_apply] using h1
    rw [hpre]
    refine setLIntegral_congr_fun hs fun φ _ => ?_
    have hw' := hw (T.symm φ)
    have hcomp : (fun x => T.symm φ (x + z)) = φ := by
      funext x
      have := congrFun (T.apply_symm_apply φ) x
      rwa [hT_apply] at this
    rw [hcomp] at hw'
    exact hw'.symm
  · exact T.measurable.aemeasurable

/-- Translation invariance of the periodic two-point function: `E[φ x * φ y] = S(y - x)`. -/
theorem latticeTwoPoint_shift (n halfL : ℕ) (lam b : ℝ) (hlam : 0 < lam)
    (x y : LatSite n halfL) :
    ∫ φ : LatSite n halfL → ℝ, φ x * φ y ∂(latticeGibbsMeasure n halfL lam b) =
      latticeTwoPoint n halfL lam b (y - x) := by
  set μ := latticeGibbsMeasure n halfL lam b
  have htr := latticeGibbsMeasure_translate_preserve n halfL lam b x
  unfold latticeTwoPoint
  conv_rhs => rw [← htr]
  have hmeas : Measurable (fun φ : LatSite n halfL → ℝ => fun u => φ (u + x)) :=
    measurable_pi_iff.mpr fun u => measurable_pi_apply (u + x)
  have hcont : AEStronglyMeasurable (fun φ : LatSite n halfL → ℝ => φ 0 * φ (y - x))
      (μ.map (fun φ u => φ (u + x))) := by
    rw [htr]
    exact ((continuous_apply 0).mul (continuous_apply (y - x))).aestronglyMeasurable
  rw [integral_map hmeas.aemeasurable hcont]
  congr 1; funext φ; simp

/-- Symmetry of the periodic two-point function: `S(-x) = S(x)`. -/
theorem latticeTwoPoint_neg (n halfL : ℕ) (lam b : ℝ) (hlam : 0 < lam) (x : LatSite n halfL) :
    latticeTwoPoint n halfL lam b (-x) = latticeTwoPoint n halfL lam b x := by
  have h1 := latticeTwoPoint_shift n halfL lam b hlam x 0
  have h2 := latticeTwoPoint_shift n halfL lam b hlam 0 x
  simp only [zero_sub, sub_zero] at h1 h2
  rw [← h1, ← h2]
  congr 1; funext φ; ring

/-- Smeared lattice covariance expressed via `latticeTwoPoint`:
`E[Z(h₁) Z(h₂)] = a⁶ ∑_{x,y} h₁(x) h₂(y) S(x - y)`. -/
theorem latticeSmear_cov_eq (n halfL : ℕ) (lam b : ℝ) (hlam : 0 < lam)
    (h₁ h₂ : LatSite n halfL → ℝ) :
    ∫ φ : LatSite n halfL → ℝ,
      ((mesh n) ^ 3 * ∑ x, h₁ x * φ x) * ((mesh n) ^ 3 * ∑ y, h₂ y * φ y)
      ∂(latticeGibbsMeasure n halfL lam b) =
    (mesh n) ^ 6 * ∑ x : LatSite n halfL, ∑ y : LatSite n halfL,
      h₁ x * h₂ y * latticeTwoPoint n halfL lam b (x - y) := by
  set μ := latticeGibbsMeasure n halfL lam b
  have hexpand : ∀ φ : LatSite n halfL → ℝ,
      ((mesh n) ^ 3 * ∑ x, h₁ x * φ x) * ((mesh n) ^ 3 * ∑ y, h₂ y * φ y) =
      (mesh n) ^ 6 * ∑ x : LatSite n halfL, ∑ y : LatSite n halfL,
        (h₁ x * h₂ y) * (φ x * φ y) := fun φ => by
    have hpow : (mesh n) ^ 3 * (mesh n) ^ 3 = (mesh n) ^ 6 := by ring
    calc ((mesh n) ^ 3 * ∑ x, h₁ x * φ x) * ((mesh n) ^ 3 * ∑ y, h₂ y * φ y)
        = ((mesh n) ^ 3 * (mesh n) ^ 3) * ((∑ x, h₁ x * φ x) * (∑ y, h₂ y * φ y)) := by ring
      _ = (mesh n) ^ 6 * ∑ x, ∑ y, (h₁ x * φ x) * (h₂ y * φ y) := by
          rw [hpow, Finset.sum_mul_sum]
      _ = (mesh n) ^ 6 * ∑ x, ∑ y, (h₁ x * h₂ y) * (φ x * φ y) := by
          congr 1; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp_rw [hexpand, integral_const_mul]
  congr 1
  have hint_xy : ∀ x y : LatSite n halfL,
      Integrable (fun φ : LatSite n halfL → ℝ => (h₁ x * h₂ y) * (φ x * φ y)) μ := by
    intro x y
    have h2 := latticeGibbsMeasure_integrable_pow_coord n halfL lam b hlam 2
    have hdom : Integrable (fun φ : LatSite n halfL → ℝ =>
        |h₁ x * h₂ y| * ((φ x) ^ 2 + (φ y) ^ 2)) μ := ((h2 x).add (h2 y)).const_mul _
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun φ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hab : |φ x * φ y| ≤ (φ x) ^ 2 + (φ y) ^ 2 := by
      rw [abs_mul]
      have hsq : 0 ≤ (|φ x| - |φ y|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (φ x), sq_abs (φ y)]
    exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)
  rw [integral_sum fun x _ => integrable_sum fun y _ => hint_xy x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_sum fun y _ => hint_xy x y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, latticeTwoPoint_shift n halfL lam b hlam x y,
    ← latticeTwoPoint_neg n halfL lam b hlam (y - x), neg_sub]

/-- Reduction of Zhao's raw squared-site tree bound (`tree_upper_raw`) to
`D ≤ 12λ a³ ∑_x F₁(x) F₂(x) F₃(x) F₄(x)` using `Goel261KInputs.paired_upper` applied
to the single-site weight `δ_x` (the paper, §3). -/
theorem lattice_tree_upper_of_raw
    (S : Phi4Data) (hZ : ZhaoInputs S) (hK : Goel261KInputs S)
    (n halfL : ℕ) (hn : 1 ≤ n)
    (h₁ h₂ h₃ h₄ : LatSite n halfL → ℝ)
    (hh₁ : ∀ x, 0 ≤ h₁ x) (hh₂ : ∀ x, 0 ≤ h₂ x)
    (hh₃ : ∀ x, 0 ≤ h₃ x) (hh₄ : ∀ x, 0 ≤ h₄ x)
    (hSnn : ∀ x : LatSite n halfL, 0 ≤ S.S_lat n halfL x) :
    let F (h : LatSite n halfL → ℝ) := latticeConv n halfL (S.S_lat n halfL) h
    latticeNegHalfCum4 n halfL S.lam (S.b_c n) h₁ h₂ h₃ h₄ ≤
      12 * S.lam * (mesh n) ^ 3 *
        ∑ x : LatSite n halfL, F h₁ x * F h₂ x * F h₃ x * F h₄ x := by
  have hraw := hZ.tree_upper_raw n halfL hn h₁ h₂ h₃ h₄ hh₁ hh₂ hh₃ hh₄
  dsimp only at hraw ⊢
  refine hraw.trans ?_
  have hcoeff : 0 ≤ 12 * S.lam * (mesh n) ^ 3 := by
    have := S.hlam; have := mesh_pos n; positivity
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hcoeff
  have hF1 : 0 ≤ latticeConv n halfL (S.S_lat n halfL) h₁ x :=
    mul_nonneg (pow_pos (mesh_pos n) 3).le
      (Finset.sum_nonneg fun v _ => mul_nonneg (hSnn _) (hh₁ v))
  have hF2 : 0 ≤ latticeConv n halfL (S.S_lat n halfL) h₂ x :=
    mul_nonneg (pow_pos (mesh_pos n) 3).le
      (Finset.sum_nonneg fun v _ => mul_nonneg (hSnn _) (hh₂ v))
  have hmul_assoc :
      latticeConv n halfL (S.S_lat n halfL) h₁ x * latticeConv n halfL (S.S_lat n halfL) h₂ x *
        latticeConv n halfL (S.S_lat n halfL) h₃ x * latticeConv n halfL (S.S_lat n halfL) h₄ x =
      latticeConv n halfL (S.S_lat n halfL) h₁ x * latticeConv n halfL (S.S_lat n halfL) h₂ x *
        (latticeConv n halfL (S.S_lat n halfL) h₃ x * latticeConv n halfL (S.S_lat n halfL) h₄ x) := by
    ring
  rw [hmul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hF1 hF2)
  have ha3 : 0 < (mesh n) ^ 3 := pow_pos (mesh_pos n) 3
  let δ : LatSite n halfL → ℝ := fun y => if y = x then ((mesh n) ^ 3)⁻¹ else 0
  have hδ : ∀ y, 0 ≤ δ y := fun y => by
    dsimp [δ]; split_ifs <;> positivity
  have hDnn : 0 ≤ latticeNegHalfCum4 n halfL S.lam (S.b_c n) δ δ h₃ h₄ :=
    (hK.paired_upper n halfL hn (S.b_c n) δ δ h₃ h₄ hδ hδ hh₃ hh₄).1
  have hZδ : ∀ φ : LatSite n halfL → ℝ,
      (mesh n) ^ 3 * ∑ y : LatSite n halfL, δ y * φ y = φ x := fun φ => by
    dsimp [δ]
    simp [Finset.sum_ite_eq', ha3.ne']
  have hC2_δ : ∀ h : LatSite n halfL → ℝ,
      ∫ φ, ((mesh n) ^ 3 * ∑ y, δ y * φ y) * ((mesh n) ^ 3 * ∑ y, h y * φ y)
        ∂(latticeGibbsMeasure n halfL S.lam (S.b_c n)) =
      latticeConv n halfL (S.S_lat n halfL) h x := fun h => by
    rw [latticeSmear_cov_eq n halfL S.lam (S.b_c n) S.hlam δ h]
    unfold latticeConv Phi4Data.S_lat
    have hinner : ∑ y : LatSite n halfL, ∑ z : LatSite n halfL,
        δ y * h z * latticeTwoPoint n halfL S.lam (S.b_c n) (y - z) =
        ((mesh n) ^ 3)⁻¹ * ∑ z : LatSite n halfL,
          latticeTwoPoint n halfL S.lam (S.b_c n) (x - z) * h z := by
      have hterm : ∀ y : LatSite n halfL,
          (∑ z, δ y * h z * latticeTwoPoint n halfL S.lam (S.b_c n) (y - z)) =
          if y = x then ((mesh n) ^ 3)⁻¹ *
            ∑ z, latticeTwoPoint n halfL S.lam (S.b_c n) (x - z) * h z else 0 := by
        intro y; dsimp [δ]; split_ifs with hy
        · subst hy; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
        · simp
      simp_rw [hterm]
      simp [Finset.sum_ite_eq']
    rw [hinner]
    have hpow : (mesh n) ^ 6 * ((mesh n) ^ 3)⁻¹ = (mesh n) ^ 3 := by
      have : (mesh n) ^ 6 = (mesh n) ^ 3 * (mesh n) ^ 3 := by ring
      rw [this]; field_simp
    rw [← mul_assoc, hpow]
  unfold latticeNegHalfCum4 at hDnn
  dsimp only at hDnn
  rw [hC2_δ h₃, hC2_δ h₄] at hDnn
  simp_rw [hZδ] at hDnn
  have hsq_eq : (fun φ : LatSite n halfL → ℝ => φ x * φ x) = fun φ => (φ x) ^ 2 := by
    funext φ; ring
  have hsq4_eq : (fun φ : LatSite n halfL → ℝ =>
      φ x * φ x * ((mesh n) ^ 3 * ∑ y, h₃ y * φ y) * ((mesh n) ^ 3 * ∑ y, h₄ y * φ y)) =
      fun φ => (φ x) ^ 2 * ((mesh n) ^ 3 * ∑ y, h₃ y * φ y) * ((mesh n) ^ 3 * ∑ y, h₄ y * φ y) := by
    funext φ; ring
  rw [hsq_eq, hsq4_eq] at hDnn
  linarith

/-- Every real exponential of the centered square is integrable by the quartic tail. -/
private lemma integrable_exp_Q (n halfL : ℕ) (lam b C_a0 : ℝ) (hlam : 0 < lam) (c : ℝ) :
    Integrable (fun φ => Real.exp (c * latticeCenteredSquare n halfL C_a0 φ))
      (latticeGibbsMeasure n halfL lam b) := by
  set Q := latticeCenteredSquare n halfL C_a0
  apply integrable_gibbs_of_integrable_mul_weight n halfL lam b hlam
  have hdom := integrable_exp_neg_latticeAction_quad n halfL lam b (-2 * c) hlam
  let Kconst : ℝ := Real.exp
    (-c * (mesh n) ^ 3 * (Fintype.card (LatSite n halfL) : ℝ) * C_a0)
  refine (hdom.const_mul Kconst).congr (Eventually.of_forall fun φ => ?_)
  dsimp only [Kconst]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  dsimp [Q, latticeCenteredSquare]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Integrability of `exp (A * |Q_a(φ)|)` under any positive-coupling lattice Gibbs measure. -/
theorem latticeGibbsMeasure_integrable_exp_abs_Q
    (n halfL : ℕ) (lam b C_a0 A : ℝ) (hlam : 0 < lam) :
    Integrable (fun φ => Real.exp (A * |latticeCenteredSquare n halfL C_a0 φ|))
      (latticeGibbsMeasure n halfL lam b) := by
  set μ := latticeGibbsMeasure n halfL lam b
  set Q := latticeCenteredSquare n halfL C_a0
  have hint_exp : ∀ c : ℝ, Integrable (fun φ => Real.exp (c * Q φ)) μ :=
    integrable_exp_Q n halfL lam b C_a0 hlam
  have hpt : ∀ φ, Real.exp (A * |Q φ|) ≤ Real.exp (A * Q φ) + Real.exp (-A * Q φ) := by
    intro φ
    rcases le_total 0 (Q φ) with hq | hq
    · rw [abs_of_nonneg hq]; linarith [Real.exp_pos (-A * Q φ)]
    · rw [abs_of_nonpos hq]; ring_nf; linarith [Real.exp_pos (A * Q φ)]
  refine ((hint_exp A).add (hint_exp (-A))).mono' ?_ (Eventually.of_forall fun φ => ?_)
  · have : Continuous Q := by unfold Q latticeCenteredSquare; fun_prop
    exact (Real.continuous_exp.comp (continuous_const.mul this.abs)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpt φ

/-- Exact finite-mesh exponential tilt identity between two bare masses `b₁` and `b₂`
on `Λ_{n, halfL}`: the constant `((b₁ - b₂)/2) a³ |Λ| C_a(0)` cancels between numerator
and denominator. -/
theorem latticeGibbsMeasure_tilt_integral
    (n halfL : ℕ) (lam b₁ b₂ C_a0 : ℝ) (hlam : 0 < lam)
    (G : (LatSite n halfL → ℝ) → ℝ) (hG_meas : AEStronglyMeasurable G volume)
    (M : ℝ) (hM : ∀ φ, |G φ| ≤ M) :
    ∫ φ, G φ ∂(latticeGibbsMeasure n halfL lam b₂) =
      (∫ φ, G φ * Real.exp (((b₁ - b₂) / 2) * latticeCenteredSquare n halfL C_a0 φ)
        ∂(latticeGibbsMeasure n halfL lam b₁)) /
      (∫ φ, Real.exp (((b₁ - b₂) / 2) * latticeCenteredSquare n halfL C_a0 φ)
        ∂(latticeGibbsMeasure n halfL lam b₁)) := by
  set μ₁ := latticeGibbsMeasure n halfL lam b₁
  set μ₂ := latticeGibbsMeasure n halfL lam b₂
  set Q := latticeCenteredSquare n halfL C_a0
  haveI : IsProbabilityMeasure μ₁ := latticeGibbsMeasure_isProbabilityMeasure n halfL lam b₁ hlam
  haveI : IsProbabilityMeasure μ₂ := latticeGibbsMeasure_isProbabilityMeasure n halfL lam b₂ hlam
  obtain ⟨hZ₁_pos, hZ₁_top⟩ := latticePartition_pos_and_ne_top n halfL lam b₁ hlam
  obtain ⟨hZ₂_pos, hZ₂_top⟩ := latticePartition_pos_and_ne_top n halfL lam b₂ hlam
  let c₀ : ℝ := ((b₁ - b₂) / 2) * (mesh n) ^ 3 * (Fintype.card (LatSite n halfL) : ℝ) * C_a0
  have hw_eq : ∀ φ, latticeWeight n halfL lam b₂ φ =
      ENNReal.ofReal (Real.exp c₀) *
        ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ)) *
        latticeWeight n halfL lam b₁ φ := by
    intro φ
    unfold latticeWeight
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    dsimp [c₀, Q, latticeAction, latticeCenteredSquare]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsplit : ∀ f g : LatSite n halfL → ℝ,
        (∑ x, (lam * (φ x) ^ 4 + (b₂ / 2) * (φ x) ^ 2)) -
        (∑ x, (lam * (φ x) ^ 4 + (b₁ / 2) * (φ x) ^ 2)) =
        ((b₂ - b₁) / 2) * ∑ x, (φ x) ^ 2 := by
      intro _ _
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_; ring
    linear_combination -(mesh n ^ 3) * hsplit (fun _ => 0) (fun _ => 0)
  have hQ_cont : Continuous Q := by unfold Q latticeCenteredSquare; fun_prop
  have hexp_cont : Continuous (fun φ => Real.exp (((b₁ - b₂) / 2) * Q φ)) :=
    Real.continuous_exp.comp (continuous_const.mul hQ_cont)
  have hexp_int : Integrable (fun φ => Real.exp (((b₁ - b₂) / 2) * Q φ)) μ₁ := by
    refine (latticeGibbsMeasure_integrable_exp_abs_Q n halfL lam b₁ C_a0 |((b₁ - b₂) / 2)| hlam).mono'
      hexp_cont.aestronglyMeasurable (Eventually.of_forall fun φ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (by rw [abs_mul]))
  let I_den : ℝ := ∫ φ, Real.exp (((b₁ - b₂) / 2) * Q φ) ∂μ₁
  have hIden_pos : 0 < I_den := by
    have h1 : ∀ᵐ φ ∂μ₁, (0 : ℝ) < Real.exp (((b₁ - b₂) / 2) * Q φ) :=
      Eventually.of_forall fun φ => Real.exp_pos _
    have hne : μ₁ ≠ 0 := IsProbabilityMeasure.ne_zero μ₁
    exact integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      hexp_int |>.mpr (by
        have hsupp : Function.support (fun φ => Real.exp (((b₁ - b₂) / 2) * Q φ)) = Set.univ := by
          ext φ; simp [(Real.exp_pos _).ne']
        rw [hsupp, measure_univ]; exact zero_lt_one)
  have hlint_eq : ∀ s : Set (LatSite n halfL → ℝ), MeasurableSet s →
      ∫⁻ φ in s, ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ)) ∂μ₁ =
        (latticePartition n halfL lam b₁)⁻¹ *
          ∫⁻ φ in s, ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ)) *
            latticeWeight n halfL lam b₁ φ := by
    intro s hs
    have hw1_meas : Measurable (latticeWeight n halfL lam b₁) := by
      unfold latticeWeight latticeAction
      exact ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (by fun_prop))
    change ∫⁻ φ in s, ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ))
        ∂((latticePartition n halfL lam b₁)⁻¹ • volume.withDensity (latticeWeight n halfL lam b₁)) = _
    rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    congr 1
    have hw_exp_meas : Measurable (fun φ => ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ))) :=
      ENNReal.continuous_ofReal.measurable.comp hexp_cont.measurable
    rw [restrict_withDensity hs, lintegral_withDensity_eq_lintegral_mul _ hw1_meas hw_exp_meas]
    refine lintegral_congr fun φ => by dsimp only [Pi.mul_apply]; exact mul_comm _ _
  have hZ₂_eq : latticePartition n halfL lam b₂ =
      ENNReal.ofReal (Real.exp c₀) * latticePartition n halfL lam b₁ * ENNReal.ofReal I_den := by
    have hIden_lint : ENNReal.ofReal I_den =
        ∫⁻ φ, ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ)) ∂μ₁ :=
      (ofReal_integral_eq_lintegral_ofReal hexp_int (Eventually.of_forall fun _ => (Real.exp_pos _).le))
    have h1 := hlint_eq Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ, Measure.restrict_univ] at h1
    rw [hIden_lint, h1]
    have hcancel : latticePartition n halfL lam b₁ * (latticePartition n halfL lam b₁)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel hZ₁_pos.ne' hZ₁_top
    calc latticePartition n halfL lam b₂
        = ∫⁻ φ, latticeWeight n halfL lam b₂ φ := rfl
      _ = ∫⁻ φ, ENNReal.ofReal (Real.exp c₀) *
            (ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ)) * latticeWeight n halfL lam b₁ φ) := by
          refine lintegral_congr fun φ => by rw [hw_eq φ, mul_assoc]
      _ = ENNReal.ofReal (Real.exp c₀) *
            ∫⁻ φ, ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ)) * latticeWeight n halfL lam b₁ φ :=
          lintegral_const_mul _ ((ENNReal.continuous_ofReal.measurable.comp hexp_cont.measurable).mul
            (by unfold latticeWeight latticeAction; exact ENNReal.continuous_ofReal.measurable.comp
                  (Real.continuous_exp.measurable.comp (by fun_prop))))
      _ = ENNReal.ofReal (Real.exp c₀) * latticePartition n halfL lam b₁ *
            ((latticePartition n halfL lam b₁)⁻¹ *
              ∫⁻ φ, ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ)) * latticeWeight n halfL lam b₁ φ) := by
          rw [mul_assoc, ← mul_assoc (latticePartition n halfL lam b₁), hcancel, one_mul]
  have hμ₂_eq : μ₂ = (ENNReal.ofReal I_den)⁻¹ •
      μ₁.withDensity (fun φ => ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ))) := by
    ext s hs
    have hwd : (μ₁.withDensity (fun φ => ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ)))) s =
        ∫⁻ φ in s, ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ)) ∂μ₁ :=
      withDensity_apply _ hs
    rw [Measure.smul_apply, smul_eq_mul, hwd, hlint_eq s hs]
    change (latticePartition n halfL lam b₂)⁻¹ * (volume.withDensity (latticeWeight n halfL lam b₂)) s = _
    rw [withDensity_apply _ hs, hZ₂_eq]
    have hsplit_s : ∫⁻ φ in s, latticeWeight n halfL lam b₂ φ =
        ENNReal.ofReal (Real.exp c₀) *
          ∫⁻ φ in s, ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ)) * latticeWeight n halfL lam b₁ φ := by
      have hw_s : ∀ φ, latticeWeight n halfL lam b₂ φ =
          ENNReal.ofReal (Real.exp c₀) *
            (ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ)) * latticeWeight n halfL lam b₁ φ) :=
        fun φ => by rw [hw_eq φ, mul_assoc]
      simp_rw [hw_s]
      exact lintegral_const_mul _ ((ENNReal.continuous_ofReal.measurable.comp hexp_cont.measurable).mul
        (by unfold latticeWeight latticeAction; exact ENNReal.continuous_ofReal.measurable.comp
              (Real.continuous_exp.measurable.comp (by fun_prop))))
    rw [hsplit_s]
    have hc₀_pos : ENNReal.ofReal (Real.exp c₀) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos c₀)).ne'
    have hc₀_top : ENNReal.ofReal (Real.exp c₀) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hId_pos : ENNReal.ofReal I_den ≠ 0 := (ENNReal.ofReal_pos.mpr hIden_pos).ne'
    have hId_top : ENNReal.ofReal I_den ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.mul_inv (Or.inl (mul_ne_zero hc₀_pos hZ₁_pos.ne')) (Or.inl (ENNReal.mul_ne_top hc₀_top hZ₁_top)),
      ENNReal.mul_inv (Or.inl hc₀_pos) (Or.inl hc₀_top)]
    have hcancel_c : (ENNReal.ofReal (Real.exp c₀))⁻¹ * ENNReal.ofReal (Real.exp c₀) = 1 :=
      ENNReal.inv_mul_cancel hc₀_pos hc₀_top
    calc ((ENNReal.ofReal (Real.exp c₀))⁻¹ * (latticePartition n halfL lam b₁)⁻¹) * (ENNReal.ofReal I_den)⁻¹ *
          (ENNReal.ofReal (Real.exp c₀) *
            ∫⁻ φ in s, ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ)) * latticeWeight n halfL lam b₁ φ)
        = (ENNReal.ofReal I_den)⁻¹ * ((latticePartition n halfL lam b₁)⁻¹ *
            ((ENNReal.ofReal (Real.exp c₀))⁻¹ * ENNReal.ofReal (Real.exp c₀)) *
            ∫⁻ φ in s, ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ)) * latticeWeight n halfL lam b₁ φ) := by ring
      _ = (ENNReal.ofReal I_den)⁻¹ * ((latticePartition n halfL lam b₁)⁻¹ *
            ∫⁻ φ in s, ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ)) * latticeWeight n halfL lam b₁ φ) := by
          rw [hcancel_c, mul_one]
  have hw_exp_meas : Measurable (fun φ => ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ))) :=
    ENNReal.continuous_ofReal.measurable.comp hexp_cont.measurable
  rw [hμ₂_eq, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hIden_pos.le, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hw_exp_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : (fun φ => (ENNReal.ofReal (Real.exp (((b₁ - b₂) / 2) * Q φ))).toReal • G φ) =
      fun φ => G φ * Real.exp (((b₁ - b₂) / 2) * Q φ) := by
    funext φ; rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
  rw [hcongr]; dsimp [I_den]; ring

/-- A finite-volume cumulant generating function is analytic at every real parameter.
The only integrability input here is the quartic tail, proved above. -/
private lemma differentiable_latticeLogTilt (S : Phi4Data) (k n : ℕ) (b : ℝ) :
    Differentiable ℝ (latticeLogTilt S k n b) := by
  let Q := latticeCenteredSquare n (dyadicHalf k) (S.C_a0 n)
  let μ := latticeGibbsMeasure n (dyadicHalf k) S.lam (1 + b + S.B_a n)
  have he : ProbabilityTheory.integrableExpSet Q μ = univ :=
    Set.eq_univ_of_forall (integrable_exp_Q n (dyadicHalf k) S.lam (1 + b + S.B_a n)
      (S.C_a0 n) S.hlam)
  have hd : Differentiable ℝ (ProbabilityTheory.cgf Q μ) :=
    fun t => (ProbabilityTheory.analyticAt_cgf (by rw [he, interior_univ]; exact mem_univ t)).differentiableAt
  exact hd.comp (show Differentiable ℝ (fun t : ℝ => (b - t) / 2) by fun_prop)

/-- One shift. Apply the mean value bound to log Dₐ on the unordered interval
from b to b - δ. The normalization Dₐ(b) = 1 removes the additive constant. -/
theorem lattice_mass_shift (S : Phi4Data) (hG : Goel287Inputs S)
    (b : ℝ) (hb : hG.b_high ≤ b) (k : ℕ) (hk : hG.k_min ≤ k) (δ : ℝ) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∫ φ, Real.exp ((δ / 2) * latticeCenteredSquare n (dyadicHalf k) (S.C_a0 n) φ)
        ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (1 + b + S.B_a n)) ≤ C := by
  obtain ⟨M, n₀, hM⟩ := hG.prop_3_2_log_deriv b hb k hk (Set.uIcc b (b - δ)) isCompact_uIcc
  refine ⟨Real.exp (M * ‖b - δ - b‖), n₀, fun n hn => ?_⟩
  haveI := latticeGibbsMeasure_isProbabilityMeasure n (dyadicHalf k) S.lam (1 + b + S.B_a n) S.hlam
  have hbase : latticeLogTilt S k n b b = 0 := by simp [latticeLogTilt]
  have h := (convex_uIcc b (b - δ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => differentiable_latticeLogTilt S k n b t) (hM n hn)
    left_mem_uIcc right_mem_uIcc
  rw [hbase, sub_zero, Real.norm_eq_abs] at h
  have hu := (le_abs_self _).trans h
  unfold latticeLogTilt at hu
  rw [sub_sub_cancel] at hu
  exact (Real.log_le_iff_le_exp (ProbabilityTheory.mgf_pos
    (integrable_exp_Q n (dyadicHalf k) S.lam (1 + b + S.B_a n) (S.C_a0 n) S.hlam (δ / 2)))).mp hu

/-- Combine the two proved one-shift estimates at δ = ±2A (§4, Lemma 4.1). -/
theorem lattice_exp_moment_of_mass_shift
    (S : Phi4Data) (hG : Goel287Inputs S)
    (b : ℝ) (hb : hG.b_high ≤ b) (k : ℕ) (hk : hG.k_min ≤ k) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∫ φ, Real.exp (A * |latticeCenteredSquare n (dyadicHalf k) (S.C_a0 n) φ|)
        ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (1 + b + S.B_a n)) ≤ C := by
  obtain ⟨C₁, n₁, h₁⟩ := lattice_mass_shift S hG b hb k hk (2 * A)
  obtain ⟨C₂, n₂, h₂⟩ := lattice_mass_shift S hG b hb k hk (-(2 * A))
  refine ⟨C₁ + C₂, max n₁ n₂, fun n hn => ?_⟩
  have h1n := h₁ n (le_trans (le_max_left _ _) hn)
  have h2n := h₂ n (le_trans (le_max_right _ _) hn)
  set μ := latticeGibbsMeasure n (dyadicHalf k) S.lam (1 + b + S.B_a n)
  set Q := latticeCenteredSquare n (dyadicHalf k) (S.C_a0 n)
  have hpt : ∀ φ, Real.exp (A * |Q φ|) ≤ Real.exp (A * Q φ) + Real.exp (-A * Q φ) := by
    intro φ
    rcases le_total 0 (Q φ) with hq | hq
    · rw [abs_of_nonneg hq]; linarith [Real.exp_pos (-A * Q φ)]
    · rw [abs_of_nonpos hq]; ring_nf; linarith [Real.exp_pos (A * Q φ)]
  have h1n' : ∫ φ, Real.exp (A * Q φ) ∂μ ≤ C₁ := by
    simpa [show (2 * A) / 2 = A by ring] using h1n
  have h2n' : ∫ φ, Real.exp (-A * Q φ) ∂μ ≤ C₂ := by
    simpa [show -(2 * A) / 2 = -A by ring] using h2n
  have hint_exp : ∀ c : ℝ, Integrable (fun φ => Real.exp (c * Q φ)) μ :=
    integrable_exp_Q n (dyadicHalf k) S.lam (1 + b + S.B_a n) (S.C_a0 n) S.hlam
  have hint_abs : Integrable (fun φ => Real.exp (A * |Q φ|)) μ := by
    refine ((hint_exp A).add (hint_exp (-A))).mono' ?_ (Eventually.of_forall fun φ => ?_)
    · have : Continuous Q := by unfold Q latticeCenteredSquare; fun_prop
      exact (Real.continuous_exp.comp (continuous_const.mul this.abs)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hpt φ
  calc ∫ φ, Real.exp (A * |Q φ|) ∂μ
      ≤ ∫ φ, (Real.exp (A * Q φ) + Real.exp (-A * Q φ)) ∂μ :=
        integral_mono hint_abs ((hint_exp A).add (hint_exp (-A))) hpt
    _ = (∫ φ, Real.exp (A * Q φ) ∂μ) + (∫ φ, Real.exp (-A * Q φ) ∂μ) :=
        integral_add (hint_exp A) (hint_exp (-A))
    _ ≤ C₁ + C₂ := add_le_add h1n' h2n'

/-- Coordinate-0 reflection on the periodic cubic lattice `Λ_{n, halfL}`:
`x ↦ (-x 0, x 1, x 2)`, which fixes the two opposite layers `x 0 = 0` and `x 0 = N / 2`. -/
def latticeReflect0 (n halfL : ℕ) (x : LatSite n halfL) : LatSite n halfL :=
  fun i => if i = 0 then -x 0 else x i

/-- Positive open half-torus `{x ∈ Λ_{n, halfL} : 0 < x₀.val ∧ 2 * x₀.val < N}`. -/
def latticePosHalf0 (n halfL : ℕ) : Set (LatSite n halfL) :=
  {x : LatSite n halfL | 0 < (x 0).val ∧ 2 * (x 0).val < sideCount n halfL}

private lemma sideCount_eq_two_mul (n halfL : ℕ) :
    sideCount n halfL = 2 * ((halfL + 1) * 2 ^ n) := by
  unfold sideCount evenSide; ring

private lemma latticeReflect0_invol (n halfL : ℕ) (x : LatSite n halfL) :
    latticeReflect0 n halfL (latticeReflect0 n halfL x) = x := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [latticeReflect0]
  · simp [latticeReflect0, hi]

private lemma latticeReflect0_val_of_ne_zero (n halfL : ℕ) {k : ZMod (sideCount n halfL)}
    (hk : k.val ≠ 0) : (-k).val = sideCount n halfL - k.val := by
  have hk_ne : k ≠ 0 := fun h => hk (by rw [h, ZMod.val_zero])
  rw [ZMod.neg_val]
  simp [hk_ne]

/-- **Opposite-layer reflection positivity on the periodic cubic lattice `Λ_{n, halfL}`**:
for any finite polynomial `F` of lattice variables supported in the open positive half-torus
`0 < x₀ < N/2`, `0 ≤ E[F(φ) * F(φ ∘ θ₀)]` under `latticeGibbsMeasure n halfL lam b` (`λ > 0`). -/
theorem lattice_reflection_positivity_coord0 (n halfL : ℕ) (lam b : ℝ) (hlam : 0 < lam)
    (P : FieldPoly)
    (hsupp : ∀ (k : Fin P.terms) (j : Fin (P.deg k)) (x : LatSite n halfL),
      P.tests k j (sitePos n halfL x) ≠ 0 → x ∈ latticePosHalf0 n halfL) :
    let μ := latticeGibbsMeasure n halfL lam b
    let evalLat (Q : FieldPoly) (φ : LatSite n halfL → ℝ) : ℝ :=
      ∑ k : Fin Q.terms, Q.coeff k * ∏ j : Fin (Q.deg k), latticeSmear n halfL (Q.tests k j) φ
    0 ≤ ∫ φ : LatSite n halfL → ℝ,
      evalLat P φ * evalLat P (fun x => φ (latticeReflect0 n halfL x)) ∂μ := by
  dsimp only
  set μ := latticeGibbsMeasure n halfL lam b
  set evalLat : (LatSite n halfL → ℝ) → ℝ := fun φ =>
    ∑ k : Fin P.terms, P.coeff k * ∏ j : Fin (P.deg k), latticeSmear n halfL (P.tests k j) φ
  set M : ℕ := (halfL + 1) * 2 ^ n
  have hN : sideCount n halfL = 2 * M := sideCount_eq_two_mul n halfL
  have hM_pos : 0 < M := by positivity
  -- Partition LatSite into Fix, Pos, Neg
  let isFix : LatSite n halfL → Prop := fun x => (x 0).val = 0 ∨ (x 0).val = M
  let isPos : LatSite n halfL → Prop := fun x => 0 < (x 0).val ∧ (x 0).val < M
  let isNeg : LatSite n halfL → Prop := fun x => M < (x 0).val
  letI : DecidablePred isFix := fun _ => inferInstance
  letI : DecidablePred isPos := fun _ => inferInstance
  letI : DecidablePred isNeg := fun _ => inferInstance
  have hPos_iff : ∀ x, x ∈ latticePosHalf0 n halfL ↔ isPos x := fun x => by
    simp only [latticePosHalf0, mem_setOf_eq, isPos, hN]; omega
  -- Reflection fixes Fix and swaps Pos <-> Neg
  have hRefl_fix : ∀ x, isFix x → latticeReflect0 n halfL x = x := by
    intro x hx; ext i
    by_cases hi : i = 0
    · subst hi; simp only [latticeReflect0, ↓reduceIte]
      rcases hx with h0 | hM
      · have : x 0 = 0 := by
          apply ZMod.val_injective; simpa using h0
        simp [this]
      · apply ZMod.val_injective
        rw [latticeReflect0_val_of_ne_zero n halfL (by omega)]
        omega
    · simp [latticeReflect0, hi]
  have hRefl_pos : ∀ x, isPos x → isNeg (latticeReflect0 n halfL x) := by
    intro x ⟨h1, h2⟩
    simp only [isNeg, latticeReflect0, ↓reduceIte]
    rw [latticeReflect0_val_of_ne_zero n halfL (by omega)]
    omega
  have hRefl_neg : ∀ x, isNeg x → isPos (latticeReflect0 n halfL x) := by
    intro x hx
    have hlt := (x 0).val_lt
    simp only [isPos, latticeReflect0, ↓reduceIte]
    rw [latticeReflect0_val_of_ne_zero n halfL (by omega)]
    omega
  -- Rewrite Gibbs integral as (Z.toReal)⁻¹ * ∫_volume (...) * exp(-E)
  obtain ⟨hZpos, hZtop⟩ := latticePartition_pos_and_ne_top n halfL lam b hlam
  have hZtoReal : 0 < (latticePartition n halfL lam b).toReal :=
    ENNReal.toReal_pos hZpos.ne' hZtop
  have hg_eq : (∫ φ, evalLat φ * evalLat (fun x => φ (latticeReflect0 n halfL x)) ∂μ) =
      (latticePartition n halfL lam b).toReal⁻¹ *
        ∫ φ : LatSite n halfL → ℝ,
          evalLat φ * evalLat (fun x => φ (latticeReflect0 n halfL x)) *
            Real.exp (-latticeAction n halfL lam b φ) ∂volume := by
    have hw_meas : Measurable (latticeWeight n halfL lam b) :=
      ENNReal.measurable_ofReal.comp
        ((Real.continuous_exp.comp (latticeAction_continuous n halfL lam b).neg).measurable)
    unfold μ latticeGibbsMeasure
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      integral_withDensity_eq_integral_toReal_smul hw_meas
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    simp [latticeWeight, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
  rw [hg_eq]
  refine mul_nonneg (inv_nonneg.mpr hZtoReal.le) ?_
  -- Split LatSite → ℝ into (Fix → ℝ) × (Pos → ℝ) × (Pos → ℝ)
  -- First split Fix vs ¬Fix, then split ¬Fix into Pos vs Neg, then reindex Neg ≃ Pos via θ₀
  let e1 : (LatSite n halfL → ℝ) ≃ᵐ
      (({x : LatSite n halfL // isFix x} → ℝ) × ({x : LatSite n halfL // ¬isFix x} → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) isFix
  have hmp1 : MeasurePreserving e1 volume (volume.prod volume) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ => volume) isFix
  let isPosSub : {x : LatSite n halfL // ¬isFix x} → Prop := fun x => isPos x.1
  letI : DecidablePred isPosSub := fun _ => inferInstance
  let e2 : ({x : LatSite n halfL // ¬isFix x} → ℝ) ≃ᵐ
      (({x : {y // ¬isFix y} // isPosSub x} → ℝ) × ({x : {y // ¬isFix y} // ¬isPosSub x} → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) isPosSub
  have hmp2 : MeasurePreserving e2 volume (volume.prod volume) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ => volume) isPosSub
  -- Equiv between {x : {y // ¬isFix y} // ¬isPosSub x} and {x : {y // ¬isFix y} // isPosSub x} via θ₀
  have hNeg_iff : ∀ x : {y : LatSite n halfL // ¬isFix y}, ¬isPosSub x ↔ isNeg x.1 := fun x => by
    have hlt := (x.1 0).val_lt
    have hnf := x.2
    simp only [isPosSub, isPos, isFix, isNeg] at hnf ⊢
    omega
  let reflSub : {x : {y // ¬isFix y} // ¬isPosSub x} ≃ {x : {y // ¬isFix y} // isPosSub x} :=
    { toFun := fun x => ⟨⟨latticeReflect0 n halfL x.1.1, fun hf => by
        have hpos := hRefl_neg x.1.1 ((hNeg_iff x.1).mp x.2)
        simp only [isFix, isPos] at hf hpos; omega⟩,
        hRefl_neg x.1.1 ((hNeg_iff x.1).mp x.2)⟩
      invFun := fun x => ⟨⟨latticeReflect0 n halfL x.1.1, fun hf => by
        have hneg := hRefl_pos x.1.1 x.2
        simp only [isFix, isNeg] at hf hneg; omega⟩,
        (hNeg_iff _).mpr (hRefl_pos x.1.1 x.2)⟩
      left_inv := fun x => by ext1; ext1; exact latticeReflect0_invol n halfL x.1.1
      right_inv := fun x => by ext1; ext1; exact latticeReflect0_invol n halfL x.1.1 }
  let e3 : ({x : {y // ¬isFix y} // ¬isPosSub x} → ℝ) ≃ᵐ
      ({x : {y // ¬isFix y} // isPosSub x} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) reflSub
  have hmp3 : MeasurePreserving e3 volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => volume) reflSub
  let FixT := {x : LatSite n halfL // isFix x} → ℝ
  let PosT := {x : {y // ¬isFix y} // isPosSub x} → ℝ
  let fullEquiv : (LatSite n halfL → ℝ) ≃ᵐ (FixT × (PosT × PosT)) :=
    e1.trans ((MeasurableEquiv.refl FixT).prodCongr
      (e2.trans ((MeasurableEquiv.refl PosT).prodCongr e3)))
  have hmp_full : MeasurePreserving fullEquiv volume (volume.prod (volume.prod volume)) :=
    ((MeasurePreserving.id volume).prod (hmp2.trans ((MeasurePreserving.id volume).prod hmp3))).comp hmp1
  -- Define half-space action and glued function
  let combine : FixT → PosT → PosT → (LatSite n halfL → ℝ) :=
    fun f p q => fullEquiv.symm (f, (p, q))
  have hcomb_fix : ∀ f p q (x : LatSite n halfL) (hx : isFix x),
      combine f p q x = f ⟨x, hx⟩ := by
    intro f p q x hx
    have h1 : fullEquiv (combine f p q) = (f, (p, q)) := fullEquiv.apply_symm_apply _
    have h2 : (fullEquiv (combine f p q)).1 ⟨x, hx⟩ = f ⟨x, hx⟩ := congrFun (congrArg Prod.fst h1) _
    exact h2
  have hcomb_pos : ∀ f p q (x : LatSite n halfL) (hxf : ¬isFix x) (hxp : isPos x),
      combine f p q x = p ⟨⟨x, hxf⟩, hxp⟩ := by
    intro f p q x hxf hxp
    have h1 : fullEquiv (combine f p q) = (f, (p, q)) := fullEquiv.apply_symm_apply _
    have h2 : (fullEquiv (combine f p q)).2.1 ⟨⟨x, hxf⟩, hxp⟩ = p ⟨⟨x, hxf⟩, hxp⟩ :=
      congrFun (congrArg (Prod.fst ∘ Prod.snd) h1) _
    exact h2
  have hcomb_neg : ∀ f p q (x : LatSite n halfL) (hxf : ¬isFix x) (hxn : ¬isPos x),
      combine f p q x = q (reflSub ⟨⟨x, hxf⟩, hxn⟩) := by
    intro f p q x hxf hxn
    have h1 : fullEquiv (combine f p q) = (f, (p, q)) := fullEquiv.apply_symm_apply _
    have h2 : e3 (e2 (e1 (combine f p q)).2).2 (reflSub ⟨⟨x, hxf⟩, hxn⟩) =
        q (reflSub ⟨⟨x, hxf⟩, hxn⟩) :=
      congrFun (congrArg (Prod.snd ∘ Prod.snd) h1) _
    have he3 : ∀ (ψ : {y : {z // ¬isFix z} // ¬isPosSub y} → ℝ) (u),
        e3 ψ (reflSub u) = ψ u := fun ψ u => Equiv.piCongrLeft_apply_apply (fun _ => ℝ) reflSub ψ u
    rw [he3] at h2
    exact h2
  -- Show combine f p q ∘ θ₀ = combine f q p!
  have hcomb_refl : ∀ f p q,
      (fun x => combine f p q (latticeReflect0 n halfL x)) = combine f q p := by
    intro f p q; funext x
    by_cases hxf : isFix x
    · rw [hRefl_fix x hxf, hcomb_fix f p q x hxf, hcomb_fix f q p x hxf]
    · by_cases hxp : isPos x
      · have hrxn : isNeg (latticeReflect0 n halfL x) := hRefl_pos x hxp
        have hrxf : ¬isFix (latticeReflect0 n halfL x) := by
          simp only [isFix, isNeg] at hrxn ⊢; omega
        have hrnp : ¬isPos (latticeReflect0 n halfL x) := by
          simp only [isPos, isNeg] at hrxn ⊢; omega
        rw [hcomb_neg f p q _ hrxf hrnp, hcomb_pos f q p x hxf hxp]
        congr 1; ext1; ext1; exact latticeReflect0_invol n halfL x
      · have hxn : isNeg x := (hNeg_iff ⟨x, hxf⟩).mp hxp
        have hrxp : isPos (latticeReflect0 n halfL x) := hRefl_neg x hxn
        have hrxf : ¬isFix (latticeReflect0 n halfL x) := by
          simp only [isFix, isPos] at hrxp ⊢; omega
        rw [hcomb_pos f p q _ hrxf hrxp, hcomb_neg f q p x hxf hxp]
        rfl
  -- Show evalLat (combine f p q) depends only on p!
  have heval_pos_only : ∀ f₁ f₂ p q₁ q₂,
      evalLat (combine f₁ p q₁) = evalLat (combine f₂ p q₂) := by
    intro f₁ f₂ p q₁ q₂
    dsimp only [evalLat]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; refine Finset.prod_congr rfl fun j _ => ?_
    unfold latticeSmear; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hzero : P.tests k j (sitePos n halfL x) = 0
    · simp [hzero]
    · have hxp : isPos x := (hPos_iff x).mp (hsupp k j x hzero)
      have hxf : ¬isFix x := by simp only [isFix, isPos] at hxp ⊢; omega
      rw [hcomb_pos f₁ p q₁ x hxf hxp, hcomb_pos f₂ p q₂ x hxf hxp]
  -- Define half-space action E_half(f, p) and fix-layer action E_fix(f)
  let fixAction : FixT → ℝ := fun f =>
    let φ := combine f 0 0
    (mesh n / 2) * ∑ x ∈ Finset.univ.filter (fun x => isFix x),
        ((φ (siteStep n halfL x 1) - φ x) ^ 2 + (φ (siteStep n halfL x 2) - φ x) ^ 2) +
      (mesh n) ^ 3 * ∑ x ∈ Finset.univ.filter (fun x => isFix x),
        (lam * (φ x) ^ 4 + (b / 2) * (φ x) ^ 2)
  let halfAction : FixT → PosT → ℝ := fun f p =>
    let φ := combine f p 0
    (mesh n / 2) * (∑ x ∈ Finset.univ.filter (fun x => (x 0).val < M),
          (φ (siteStep n halfL x 0) - φ x) ^ 2) +
    (mesh n / 2) * (∑ x ∈ Finset.univ.filter (fun x => isPos x),
          ((φ (siteStep n halfL x 1) - φ x) ^ 2 + (φ (siteStep n halfL x 2) - φ x) ^ 2)) +
    (mesh n) ^ 3 * ∑ x ∈ Finset.univ.filter (fun x => isPos x),
          (lam * (φ x) ^ 4 + (b / 2) * (φ x) ^ 2)
  -- Action decomposition: E(combine f p q) = fixAction f + halfAction f p + halfAction f q
  have hact_split : ∀ f p q,
      latticeAction n halfL lam b (combine f p q) =
        fixAction f + halfAction f p + halfAction f q := by
    intro f p q
    set φ := combine f p q
    have hstep_nz : ∀ x (j : Fin 3), j ≠ 0 → (siteStep n halfL x j) 0 = x 0 := by
      intro x j hj; simp [siteStep, hj.symm]
    have hstep_refl_nz : ∀ x (j : Fin 3), j ≠ 0 →
        latticeReflect0 n halfL (siteStep n halfL x j) =
          siteStep n halfL (latticeReflect0 n halfL x) j := by
      intro x j hj; ext i
      by_cases hi0 : i = 0
      · subst hi0; simp [latticeReflect0, siteStep, hj.symm]
      · simp [latticeReflect0, siteStep, hi0]
    -- Helper: for any x with ¬isNeg x, φ x = combine f p 0 x
    have hφ_nonneg : ∀ x, ¬isNeg x → φ x = combine f p 0 x := by
      intro x hxn
      dsimp only [φ]
      by_cases hxf : isFix x
      · rw [hcomb_fix f p q x hxf, hcomb_fix f p 0 x hxf]
      · have hxp : isPos x := by
          have hlt := (x 0).val_lt; simp only [isFix, isPos, isNeg] at hxf hxn ⊢; omega
        rw [hcomb_pos f p q x hxf hxp, hcomb_pos f p 0 x hxf hxp]
    have hφ_fix : ∀ x, isFix x → φ x = combine f 0 0 x := fun x hx => by
      dsimp only [φ]
      rw [hcomb_fix f p q x hx, hcomb_fix f 0 0 x hx]
    haveI : Fact (1 < sideCount n halfL) := ⟨by omega⟩
    have hstep0_nonneg : ∀ x, (x 0).val < M → ¬isNeg x ∧ ¬isNeg (siteStep n halfL x 0) := by
      intro x hx
      refine ⟨by simp [isNeg]; omega, ?_⟩
      simp only [isNeg, siteStep, ↓reduceIte]
      have h1 : (x 0 + 1).val = ((x 0).val + 1) % sideCount n halfL := by
        rw [ZMod.val_add, ZMod.val_one]
      have hlt_N : (x 0).val + 1 < sideCount n halfL := by omega
      rw [h1, Nat.mod_eq_of_lt hlt_N]
      omega
    -- Bijection on coord-0 edges: e0 x := latticeReflect0 (siteStep x 0) maps {(x 0).val < M} onto {M ≤ (x 0).val}
    let e0 : LatSite n halfL → LatSite n halfL := fun x => latticeReflect0 n halfL (siteStep n halfL x 0)
    have he0_invol : ∀ x, e0 (e0 x) = x := by
      intro x; ext i
      by_cases hi0 : i = 0
      · subst hi0; simp [e0, latticeReflect0, siteStep]
      · simp [e0, latticeReflect0, siteStep, hi0]
    have he0_step : ∀ x, siteStep n halfL (e0 x) 0 = latticeReflect0 n halfL x := by
      intro x; ext i
      by_cases hi0 : i = 0
      · subst hi0; simp [e0, latticeReflect0, siteStep]
      · simp [e0, latticeReflect0, siteStep, hi0]
    have he0_mem : ∀ x, (x 0).val < M ↔ ¬((e0 x 0).val < M) := by
      intro x
      have hlt := (x 0).val_lt
      have hstep_val : (siteStep n halfL x 0 0).val = ((x 0).val + 1) % sideCount n halfL := by
        simp only [siteStep, ↓reduceIte, ZMod.val_add, ZMod.val_one]
      by_cases hlast : (x 0).val + 1 = sideCount n halfL
      · have h0 : (siteStep n halfL x 0 0).val = 0 := by rw [hstep_val, hlast, Nat.mod_self]
        have he0z : (e0 x 0).val = 0 := by
          have : siteStep n halfL x 0 0 = 0 := ZMod.val_injective _ (by simpa using h0)
          simp [e0, latticeReflect0, this]
        rw [he0z]; omega
      · have hlt2 : (x 0).val + 1 < sideCount n halfL := by omega
        have hne0 : (siteStep n halfL x 0 0).val ≠ 0 := by
          rw [hstep_val, Nat.mod_eq_of_lt hlt2]; omega
        have he0v : (e0 x 0).val = sideCount n halfL - ((x 0).val + 1) := by
          simp only [e0, latticeReflect0, ↓reduceIte]
          rw [latticeReflect0_val_of_ne_zero n halfL hne0, hstep_val, Nat.mod_eq_of_lt hlt2]
        rw [he0v]; omega
    -- Now split each of the 3 sums in latticeAction
    -- (1) Site potential sum: univ = Fix ∪ Pos ∪ Neg
    have hsite_split :
        (∑ x : LatSite n halfL, (lam * (φ x) ^ 4 + (b / 2) * (φ x) ^ 2)) =
        (∑ x ∈ Finset.univ.filter isFix, (lam * (combine f 0 0 x) ^ 4 + (b / 2) * (combine f 0 0 x) ^ 2)) +
        (∑ x ∈ Finset.univ.filter isPos, (lam * (combine f p 0 x) ^ 4 + (b / 2) * (combine f p 0 x) ^ 2)) +
        (∑ x ∈ Finset.univ.filter isPos, (lam * (combine f q 0 x) ^ 4 + (b / 2) * (combine f q 0 x) ^ 2)) := by
      have hpart1 := (Finset.sum_filter_add_sum_filter_not Finset.univ isFix
        (fun x => lam * (φ x) ^ 4 + (b / 2) * (φ x) ^ 2)).symm
      rw [hpart1]
      have hpart2 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun x => ¬isFix x)) isPos
        (fun x => lam * (φ x) ^ 4 + (b / 2) * (φ x) ^ 2)).symm
      rw [hpart2, ← add_assoc]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun x hx => ?_
          rw [hφ_fix x (Finset.mem_filter.mp hx).2]
        · have hf_eq : (Finset.univ.filter (fun x => ¬isFix x)).filter isPos =
              Finset.univ.filter isPos := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isFix, isPos]; omega
          rw [hf_eq]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxp := (Finset.mem_filter.mp hx).2
          rw [hφ_nonneg x (by simp only [isPos, isNeg] at hxp ⊢; omega)]
      · have hf_neg : (Finset.univ.filter (fun x => ¬isFix x)).filter (fun x => ¬isPos x) =
            Finset.univ.filter isNeg := by
          ext x; have := (x 0).val_lt; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            isFix, isPos, isNeg]; omega
        rw [hf_neg]
        refine Finset.sum_bij (fun x _ => latticeReflect0 n halfL x)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRefl_neg x (Finset.mem_filter.mp hx).2⟩)
          (fun x₁ _ x₂ _ h => by
            have := congrArg (latticeReflect0 n halfL) h
            rwa [latticeReflect0_invol, latticeReflect0_invol] at this)
          (fun y hy => ⟨latticeReflect0 n halfL y,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRefl_pos y (Finset.mem_filter.mp hy).2⟩,
            latticeReflect0_invol n halfL y⟩)
          (fun x hx => ?_)
        have hxn := (Finset.mem_filter.mp hx).2
        have hrxp := hRefl_neg x hxn
        have hval : φ x = combine f q 0 (latticeReflect0 n halfL x) := by
          dsimp only [φ]
          have h1 := congrFun (hcomb_refl f p q) (latticeReflect0 n halfL x)
          rw [latticeReflect0_invol] at h1
          rw [h1]
          by_cases hrxf : isFix (latticeReflect0 n halfL x)
          · simp only [isFix, isPos] at hrxf hrxp; omega
          · rw [hcomb_pos f q p _ hrxf hrxp, hcomb_pos f q 0 _ hrxf hrxp]
        rw [hval]
    -- (2) Transverse gradient sum (j = 1, 2): identical Fix / Pos / Neg split
    have htrans_split :
        (∑ x : LatSite n halfL, ((φ (siteStep n halfL x 1) - φ x) ^ 2 +
            (φ (siteStep n halfL x 2) - φ x) ^ 2)) =
        (∑ x ∈ Finset.univ.filter isFix, ((combine f 0 0 (siteStep n halfL x 1) - combine f 0 0 x) ^ 2 +
            (combine f 0 0 (siteStep n halfL x 2) - combine f 0 0 x) ^ 2)) +
        (∑ x ∈ Finset.univ.filter isPos, ((combine f p 0 (siteStep n halfL x 1) - combine f p 0 x) ^ 2 +
            (combine f p 0 (siteStep n halfL x 2) - combine f p 0 x) ^ 2)) +
        (∑ x ∈ Finset.univ.filter isPos, ((combine f q 0 (siteStep n halfL x 1) - combine f q 0 x) ^ 2 +
            (combine f q 0 (siteStep n halfL x 2) - combine f q 0 x) ^ 2)) := by
      have hpart1 := (Finset.sum_filter_add_sum_filter_not Finset.univ isFix
        (fun x => (φ (siteStep n halfL x 1) - φ x) ^ 2 + (φ (siteStep n halfL x 2) - φ x) ^ 2)).symm
      rw [hpart1]
      have hpart2 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun x => ¬isFix x)) isPos
        (fun x => (φ (siteStep n halfL x 1) - φ x) ^ 2 + (φ (siteStep n halfL x 2) - φ x) ^ 2)).symm
      rw [hpart2, ← add_assoc]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun x hx => ?_
          have hxf := (Finset.mem_filter.mp hx).2
          have h1 : isFix (siteStep n halfL x 1) := by simpa [isFix, hstep_nz x 1 (by decide)] using hxf
          have h2 : isFix (siteStep n halfL x 2) := by simpa [isFix, hstep_nz x 2 (by decide)] using hxf
          rw [hφ_fix x hxf, hφ_fix _ h1, hφ_fix _ h2]
        · have hf_eq : (Finset.univ.filter (fun x => ¬isFix x)).filter isPos =
              Finset.univ.filter isPos := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isFix, isPos]; omega
          rw [hf_eq]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxp := (Finset.mem_filter.mp hx).2
          have h1 : ¬isNeg (siteStep n halfL x 1) := by
            simp only [isNeg, hstep_nz x 1 (by decide)]; simp only [isPos] at hxp; omega
          have h2 : ¬isNeg (siteStep n halfL x 2) := by
            simp only [isNeg, hstep_nz x 2 (by decide)]; simp only [isPos] at hxp; omega
          rw [hφ_nonneg x (by simp only [isPos, isNeg] at hxp ⊢; omega),
            hφ_nonneg _ h1, hφ_nonneg _ h2]
      · have hf_neg : (Finset.univ.filter (fun x => ¬isFix x)).filter (fun x => ¬isPos x) =
            Finset.univ.filter isNeg := by
          ext x; have := (x 0).val_lt; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            isFix, isPos, isNeg]; omega
        rw [hf_neg]
        refine Finset.sum_bij (fun x _ => latticeReflect0 n halfL x)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRefl_neg x (Finset.mem_filter.mp hx).2⟩)
          (fun x₁ _ x₂ _ h => by
            have := congrArg (latticeReflect0 n halfL) h
            rwa [latticeReflect0_invol, latticeReflect0_invol] at this)
          (fun y hy => ⟨latticeReflect0 n halfL y,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRefl_pos y (Finset.mem_filter.mp hy).2⟩,
            latticeReflect0_invol n halfL y⟩)
          (fun x hx => ?_)
        have hxn := (Finset.mem_filter.mp hx).2
        have hval_neg : ∀ z, isNeg z → φ z = combine f q 0 (latticeReflect0 n halfL z) := fun z hz => by
          dsimp only [φ]
          have hrzp := hRefl_neg z hz
          have hrzf : ¬isFix (latticeReflect0 n halfL z) := by simp only [isFix, isPos] at hrzp ⊢; omega
          have h1 := congrFun (hcomb_refl f p q) (latticeReflect0 n halfL z)
          rw [latticeReflect0_invol] at h1
          rw [h1, hcomb_pos f q p _ hrzf hrzp, hcomb_pos f q 0 _ hrzf hrzp]
        have h1 : isNeg (siteStep n halfL x 1) := by simpa [isNeg, hstep_nz x 1 (by decide)] using hxn
        have h2 : isNeg (siteStep n halfL x 2) := by simpa [isNeg, hstep_nz x 2 (by decide)] using hxn
        rw [hval_neg x hxn, hval_neg _ h1, hval_neg _ h2,
          hstep_refl_nz x 1 (by decide), hstep_refl_nz x 2 (by decide)]
    -- (3) Longitudinal gradient sum (j = 0): split into {(x 0).val < M} and {M ≤ (x 0).val}
    have hlong_split :
        (∑ x : LatSite n halfL, (φ (siteStep n halfL x 0) - φ x) ^ 2) =
        (∑ x ∈ Finset.univ.filter (fun x => (x 0).val < M),
          (combine f p 0 (siteStep n halfL x 0) - combine f p 0 x) ^ 2) +
        (∑ x ∈ Finset.univ.filter (fun x => (x 0).val < M),
          (combine f q 0 (siteStep n halfL x 0) - combine f q 0 x) ^ 2) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => (x 0).val < M)
        (fun x => (φ (siteStep n halfL x 0) - φ x) ^ 2)).symm
      rw [hpart]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨h1, h2⟩ := hstep0_nonneg x (Finset.mem_filter.mp hx).2
        rw [hφ_nonneg x h1, hφ_nonneg _ h2]
      · refine Finset.sum_bij (fun x _ => e0 x)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hnot := (Finset.mem_filter.mp hx).2
            have := he0_mem (e0 x)
            rw [he0_invol] at this
            exact this.mpr hnot⟩)
          (fun x₁ _ x₂ _ h => by
            have := congrArg e0 h; rwa [he0_invol, he0_invol] at this)
          (fun y hy => ⟨e0 y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            exact (he0_mem y).mp (Finset.mem_filter.mp hy).2⟩, he0_invol y⟩)
          (fun x hx => ?_)
        have hy_lt : (e0 x 0).val < M := by
          have hnot := (Finset.mem_filter.mp hx).2
          have := he0_mem (e0 x); rw [he0_invol] at this; exact this.mpr hnot
        obtain ⟨hy1, hy2⟩ := hstep0_nonneg (e0 x) hy_lt
        have hq_eq : ∀ z, ¬isNeg z → combine f q p z = combine f q 0 z := fun z hzn => by
          by_cases hzf : isFix z
          · rw [hcomb_fix f q p z hzf, hcomb_fix f q 0 z hzf]
          · have hzp : isPos z := by
              have := (z 0).val_lt; simp only [isFix, isPos, isNeg] at hzf hzn ⊢; omega
            rw [hcomb_pos f q p z hzf hzp, hcomb_pos f q 0 z hzf hzp]
        have hstep_y : siteStep n halfL (e0 x) 0 = latticeReflect0 n halfL x := he0_step x
        have he0_refl : latticeReflect0 n halfL (e0 x) = siteStep n halfL x 0 :=
          latticeReflect0_invol n halfL (siteStep n halfL x 0)
        have h1 : φ x = combine f q 0 (siteStep n halfL (e0 x) 0) := by
          dsimp only [φ]
          rw [hstep_y, ← hq_eq _ (by rwa [← hstep_y])]
          have := congrFun (hcomb_refl f p q) (latticeReflect0 n halfL x)
          rwa [latticeReflect0_invol] at this
        have h2 : φ (siteStep n halfL x 0) = combine f q 0 (e0 x) := by
          dsimp only [φ]
          rw [← hq_eq _ hy1, ← he0_refl]
          exact congrFun (hcomb_refl f p q) (e0 x)
        rw [h1, h2]
        ring
    -- Combine (1), (2), (3)
    unfold latticeAction
    have hgrad_split :
        (∑ x : LatSite n halfL, ∑ j : Fin 3, (φ (siteStep n halfL x j) - φ x) ^ 2) =
        (∑ x : LatSite n halfL, (φ (siteStep n halfL x 0) - φ x) ^ 2) +
        (∑ x : LatSite n halfL, ((φ (siteStep n halfL x 1) - φ x) ^ 2 +
            (φ (siteStep n halfL x 2) - φ x) ^ 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fin.sum_univ_three]; ring
    rw [hgrad_split, hlong_split, htrans_split, hsite_split]
    dsimp only [fixAction, halfAction]
    ring
  -- Change variables via fullEquiv and apply Fubini!
  let G : (LatSite n halfL → ℝ) → ℝ := fun φ =>
    evalLat φ * evalLat (fun x => φ (latticeReflect0 n halfL x)) *
      Real.exp (-latticeAction n halfL lam b φ)
  have hG_int : Integrable G volume := by
    have hG_gibbs : Integrable (fun φ => evalLat φ * evalLat (fun x => φ (latticeReflect0 n halfL x))) μ := by
      -- Expand product of two polynomials into finite sum of products of smears
      have hterm_int : ∀ (k₁ k₂ : Fin P.terms),
          Integrable (fun φ =>
            (P.coeff k₁ * ∏ j : Fin (P.deg k₁), latticeSmear n halfL (P.tests k₁ j) φ) *
            (P.coeff k₂ * ∏ j : Fin (P.deg k₂), latticeSmear n halfL (P.tests k₂ j)
              (fun x => φ (latticeReflect0 n halfL x)))) μ := by
        intro k₁ k₂
        let d₁ := P.deg k₁
        let d₂ := P.deg k₂
        let h_all : Fin (d₁ + d₂) → LatSite n halfL → ℝ := fun idx =>
          if hlt : idx.val < d₁ then
            fun x => P.tests k₁ ⟨idx.val, hlt⟩ (sitePos n halfL x)
          else
            fun x => P.tests k₂ ⟨idx.val - d₁, by omega⟩ (sitePos n halfL (latticeReflect0 n halfL x))
        have hbase := latticeGibbsMeasure_integrable_smear_prod n halfL lam b hlam h_all
        refine (hbase.const_mul (P.coeff k₁ * P.coeff k₂)).congr (Eventually.of_forall fun φ => ?_)
        have hprod_eq : (∏ i : Fin (d₁ + d₂), (mesh n ^ 3 * ∑ x, h_all i x * φ x)) =
            (∏ j : Fin d₁, latticeSmear n halfL (P.tests k₁ j) φ) *
            (∏ j : Fin d₂, latticeSmear n halfL (P.tests k₂ j) (fun x => φ (latticeReflect0 n halfL x))) := by
          rw [Fin.prod_univ_add]
          congr 1
          · refine Finset.prod_congr rfl fun j _ => ?_
            simp [h_all, latticeSmear, j.isLt]
          · refine Finset.prod_congr rfl fun j _ => ?_
            have hnot : ¬(d₁ + j.val < d₁) := by omega
            simp only [h_all, Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left,
              latticeSmear]
            congr 1
            refine Finset.sum_bij (fun x _ => latticeReflect0 n halfL x)
              (fun _ _ => Finset.mem_univ _)
              (fun x₁ _ x₂ _ h => by
                have := congrArg (latticeReflect0 n halfL) h
                rwa [latticeReflect0_invol, latticeReflect0_invol] at this)
              (fun y _ => ⟨latticeReflect0 n halfL y, Finset.mem_univ _, latticeReflect0_invol n halfL y⟩)
              (fun x _ => by rw [latticeReflect0_invol])
        dsimp only
        rw [hprod_eq]; ring
      have hexp : (fun φ => evalLat φ * evalLat (fun x => φ (latticeReflect0 n halfL x))) =
          fun φ => ∑ k₁ : Fin P.terms, ∑ k₂ : Fin P.terms,
            (P.coeff k₁ * ∏ j : Fin (P.deg k₁), latticeSmear n halfL (P.tests k₁ j) φ) *
            (P.coeff k₂ * ∏ j : Fin (P.deg k₂), latticeSmear n halfL (P.tests k₂ j)
              (fun x => φ (latticeReflect0 n halfL x))) := by
        funext φ; dsimp only [evalLat]; rw [Finset.sum_mul_sum]
      rw [hexp]
      exact integrable_sum fun k₁ _ => integrable_sum fun k₂ _ => hterm_int k₁ k₂
    have hw_meas : Measurable (latticeWeight n halfL lam b) :=
      ENNReal.measurable_ofReal.comp
        ((Real.continuous_exp.comp (latticeAction_continuous n halfL lam b).neg).measurable)
    have hwd : Integrable (fun φ => evalLat φ * evalLat (fun x => φ (latticeReflect0 n halfL x)))
        (volume.withDensity (latticeWeight n halfL lam b)) := by
      have h1 := hG_gibbs.smul_measure (c := latticePartition n halfL lam b) hZtop
      have hsm : latticePartition n halfL lam b • μ = volume.withDensity (latticeWeight n halfL lam b) := by
        unfold μ latticeGibbsMeasure
        rw [smul_smul, ENNReal.mul_inv_cancel hZpos.ne' hZtop, one_smul]
      rwa [hsm] at h1
    rw [integrable_withDensity_iff_integrable_smul₀' hw_meas.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hwd
    refine hwd.congr (Eventually.of_forall fun φ => ?_)
    simp [G, latticeWeight, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
  have hchange : ∫ φ, G φ ∂volume =
      ∫ y : FixT × (PosT × PosT), G (fullEquiv.symm y) ∂(volume.prod (volume.prod volume)) := by
    have h1 := hmp_full.integral_comp' (g := fun y => G (fullEquiv.symm y))
    simpa [Function.comp_def] using h1.symm.symm
  rw [hchange]
  have hG_comp_int : Integrable (fun y : FixT × (PosT × PosT) => G (fullEquiv.symm y))
      (volume.prod (volume.prod volume)) :=
    (hmp_full.symm fullEquiv).integrable_comp_of_integrable hG_int
  rw [integral_prod _ hG_comp_int]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hG_comp_int.prod_right_ae] with f hf_int
  rw [integral_prod _ hf_int]
  -- Evaluate G (combine f p q) = exp(-fixAction f) * H(f, p) * H(f, q)
  let H : FixT → PosT → ℝ := fun f p =>
    evalLat (combine f p 0) * Real.exp (-halfAction f p)
  have hG_factor : ∀ p q : PosT,
      G (fullEquiv.symm (f, (p, q))) = Real.exp (-fixAction f) * (H f p * H f q) := by
    intro p q
    change evalLat (combine f p q) * evalLat (fun x => combine f p q (latticeReflect0 n halfL x)) *
      Real.exp (-latticeAction n halfL lam b (combine f p q)) = _
    rw [hcomb_refl f p q, heval_pos_only f f p q 0, heval_pos_only f f q p 0, hact_split f p q]
    have hexp : Real.exp (-(fixAction f + halfAction f p + halfAction f q)) =
        Real.exp (-fixAction f) * (Real.exp (-halfAction f p) * Real.exp (-halfAction f q)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp]
    dsimp only [H]
    ring
  simp_rw [hG_factor, integral_const_mul, integral_mul_const]
  change (0 : ℝ) ≤ Real.exp (-fixAction f) * ((∫ (a : PosT), H f a) * ∫ (a : PosT), H f a)
  exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)

end Phi4Critical.Proofs.LatticeBasics
end
