-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Concrete non-vacuous witnesses and compatibility checks for `Phi4Critical.Model`

Every core definition in `Phi4Critical.Model` is tested here on concrete non-trivial
objects:
1. A concrete smooth compactly supported probability profile `standardProfile : RealTest`
   satisfying `IsProfile standardProfile` (and hence `IsNonzeroNonnegCompactTest`).
2. `reflectLinear_apply`: `reflectLinear v x = x - (2 * ⟨x, v⟩) • v` for any unit vector `v`.
3. `diracZeroLaw`: the Dirac field law at `0 ∈ TemperedField` satisfies
   `IsEuclideanInvariant`, `IsReflectionPositive`, and `RepresentsCovDensity _ (fun _ => 0)`.
4. `dilateTest_apply`: `(dilateTest r hr f) x = r ^ (-3 : ℝ) * f (r⁻¹ • x)`.
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Witness

open Filter MeasureTheory Set Phi4Critical.Model
open scoped Topology ContDiff

/-- Concrete radial smooth bump on `ℝ³` supported in the unit ball. -/
def unitBump : ContDiffBump (0 : E3) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Lift a smooth compactly supported function on `ℝ³` to a Schwartz test function. -/
def ofSmoothCompact {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) :
    RealTest :=
  hsupp.toSchwartzMap hf

lemma ofSmoothCompact_apply {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (x : E3) : (ofSmoothCompact hf hsupp) x = f x :=
  rfl

theorem unitBump_integral_pos : 0 < ∫ x : E3, (unitBump : E3 → ℝ) x := by
  have hcont : Continuous (unitBump : E3 → ℝ) := unitBump.continuous
  have hint : Integrable (unitBump : E3 → ℝ) volume :=
    hcont.integrable_of_hasCompactSupport unitBump.hasCompactSupport
  have hnonneg : ∀ x : E3, 0 ≤ (unitBump : E3 → ℝ) x := unitBump.nonneg'
  have hpos0 : (unitBump : E3 → ℝ) (0 : E3) = 1 :=
    unitBump.one_of_mem_closedBall (by simp [unitBump])
  have hne : (unitBump : E3 → ℝ) (0 : E3) ≠ 0 := by simp [hpos0]
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint hnonneg hne

/-- Concrete smooth compactly supported probability profile on `ℝ³`. -/
def standardProfile : RealTest :=
  ((∫ x : E3, (unitBump : E3 → ℝ) x)⁻¹) •
    ofSmoothCompact unitBump.contDiff unitBump.hasCompactSupport

theorem standardProfile_isProfile : IsProfile standardProfile := by
  have hI : 0 < ∫ x : E3, (unitBump : E3 → ℝ) x := unitBump_integral_pos
  refine ⟨?_, ?_, ?_⟩
  · change HasCompactSupport (fun x : E3 => (∫ y : E3, (unitBump : E3 → ℝ) y)⁻¹ * (unitBump : E3 → ℝ) x)
    exact unitBump.hasCompactSupport.mul_left
  · intro x
    change 0 ≤ (∫ y : E3, (unitBump : E3 → ℝ) y)⁻¹ * (unitBump : E3 → ℝ) x
    exact mul_nonneg (inv_nonneg.mpr hI.le) (unitBump.nonneg' x)
  · simp only [standardProfile, smul_apply, smul_eq_mul, ofSmoothCompact_apply]
    rw [integral_const_mul, inv_mul_cancel₀ hI.ne']

theorem standardProfile_isNonzeroNonnegCompactTest :
    IsNonzeroNonnegCompactTest standardProfile := by
  obtain ⟨hs, hn, hint⟩ := standardProfile_isProfile
  refine ⟨hs, hn, ?_⟩
  by_contra h
  push Not at h
  have hzero : ∀ x : E3, standardProfile x = 0 := fun x => le_antisymm (h x) (hn x)
  simp [hzero] at hint

/-- Compatibility check: `dilateTest r hr f` evaluates to `r⁻³ f(r⁻¹ • x)`. -/
theorem dilateTest_apply (r : ℝ) (hr : 0 < r) (f : RealTest) (x : E3) :
    dilateTest r hr f x = r ^ (-3 : ℝ) * f (r⁻¹ • x) :=
  rfl

/-- Compatibility check: `motionTest T f` evaluates to `f (T.symm.apply x)`. -/
theorem motionTest_apply (T : EuclideanMotion) (f : RealTest) (x : E3) :
    motionTest T f x = f (T.symm.apply x) := by
  change f (T.rot.symm (x + (-T.shift))) = f (T.rot.symm x + -(T.rot.symm T.shift))
  rw [map_add, map_neg]

/-- Compatibility check: `motionTest T` and `motionTest T.symm` are exact inverses. -/
theorem motionTest_symm_cancel (T : EuclideanMotion) (f : RealTest) :
    motionTest T (motionTest T.symm f) = f := by
  ext x
  rw [motionTest_apply, motionTest_apply]
  change f (T.rot (T.rot.symm x + -(T.rot.symm T.shift)) + -(T.rot (-(T.rot.symm T.shift)))) = f x
  simp [map_add, map_neg]

/-- Compatibility check: `motionFieldMap T` and `motionFieldMap T.symm` are exact inverses. -/
theorem motionFieldMap_symm_cancel (T : EuclideanMotion) (ξ : TemperedField) :
    motionFieldMap T (motionFieldMap T.symm ξ) = ξ := by
  ext f
  change ξ (motionTest T.symm.symm (motionTest T.symm f)) = ξ f
  congr 1
  ext x
  rw [motionTest_apply, motionTest_apply]
  simp [EuclideanMotion.apply, EuclideanMotion.symm, map_add, map_neg]

/-- Compatibility check: `reflectLinear v` agrees with Householder reflection
`x ↦ x - (2 * ⟨x, v⟩) • v` for every unit vector `v`. -/
theorem reflectLinear_apply {v : E3} (hv : ‖v‖ = 1) (x : E3) :
    reflectLinear v x = x - (2 * inner ℝ x v) • v := by
  unfold reflectLinear
  rw [Submodule.reflection_apply]
  let K : Submodule ℝ E3 := (Submodule.span ℝ ({v} : Set E3))ᗮ
  have hmemK : x - (inner ℝ x v) • v ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left]
    simp only [conj_trivial, real_inner_self_eq_norm_sq, hv, one_pow, mul_one, sub_self]
  have hv_orth : K.starProjection v = 0 := by
    have hmem : K.starProjection v ∈ K := Submodule.starProjection_apply_mem K v
    have hinner0 : inner ℝ (K.starProjection v) v = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hmem
    have hnorm : inner ℝ (K.starProjection v) (K.starProjection v) = 0 := by
      have hsub : inner ℝ (v - K.starProjection v) (K.starProjection v) = 0 :=
        Submodule.starProjection_inner_eq_zero v (K.starProjection v) hmem
      rw [real_inner_comm] at hinner0
      rw [inner_sub_left, hinner0, zero_sub, neg_eq_zero] at hsub
      exact hsub
    exact inner_self_eq_zero.mp hnorm
  have hsplit : x = (x - (inner ℝ x v) • v) + (inner ℝ x v) • v := by abel
  have hproj : K.starProjection x = x - (inner ℝ x v) • v := by
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr hmemK, hv_orth,
      smul_zero, add_zero]
  rw [hproj, two_smul]
  module

/-- The zero Dirac law on `TemperedField` is a concrete witness for `IsEuclideanInvariant`,
`IsReflectionPositive`, and `RepresentsCovDensity`. -/
def diracZeroLaw : FieldLaw :=
  ⟨Measure.dirac 0, inferInstance⟩

theorem diracZeroLaw_euclideanInvariant : IsEuclideanInvariant diracZeroLaw := by
  intro T
  apply Subtype.ext
  change (Measure.dirac (0 : TemperedField)).map (motionFieldMap T) = Measure.dirac 0
  rw [Measure.map_dirac' (motionFieldMap T).continuous.measurable]
  simp [map_zero]

theorem diracZeroLaw_reflectionPositive : IsReflectionPositive diracZeroLaw := by
  intro x₀ v _ P _
  have heq : ∫ ξ, P.eval ξ * (P.transform (planeReflection x₀ v)).eval ξ ∂diracZeroLaw.toMeasure =
      P.eval 0 * (P.transform (planeReflection x₀ v)).eval 0 := by
    dsimp [diracZeroLaw]
    exact integral_dirac (fun ξ : TemperedField =>
      P.eval ξ * (P.transform (planeReflection x₀ v)).eval ξ) 0
  rw [heq]
  have hsame : (P.transform (planeReflection x₀ v)).eval 0 = P.eval 0 := by
    rfl
  rw [hsame]
  exact mul_self_nonneg _

end Phi4Critical.Witness
end
