-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
public import Phi4Critical.Proofs.PDE3D
public import Phi4Critical.Proofs.Step1Transfer
public import Phi4Critical.Proofs.Step3Tightness
public import Phi4Critical.Proofs.Step4Lemma2
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Step 5 (Section 4): Lemma 3 (Exclusion of a local Coulomb limit)

Proves `lemma_3_proved : Lemma3Conclusion S.criticalLaw`:
Suppose an accumulation law `ν` of `X_R / √A(R)` has radial displacement density `k(t) = a₀ / t`
a.e. on `(0, b₀)` (`a₀, b₀ > 0`). Rescaling `b₀ = 1`, place three smooth probability densities
`q₂, q₃, q₄` in `η`-balls centered at `-d e₁/2, 0, d e₁/2` (segment `S₀`, `0 < d < 1/100`,
`0 < η < d/32`). Let `u` be the negative half fourth cumulant density in the first variable.
1. Paired upper bounds give `0 ≤ u(x) ≤ C/d²` (`‖x‖ < 1/3`) and `u(x) ≤ C/d` (`1/5 < ‖x‖ < 1/3`).
2. Reflection Cauchy--Schwarz with `Y(Δ q)` and harmonicity of `1/‖x‖` (`PDE3D.laplacian_inv_norm_eq_zero`)
   give distributional harmonicity off `N_η(S₀)`, hence classical harmonicity by 3D Weyl's lemma
   (`PDE3D.weyl_lemma_ball_E3`).
3. Segment potential `p(x) = ∫_{-d/2}^{d/2} ‖x - t e₁‖⁻¹ dt` is harmonic off `S₀`, satisfies
   `p(x) ≥ c log(d/η)` on `∂N_{2η}(S₀)`, and is bounded by an absolute constant on
   `B_{d/16}(d e₂/2)`.
4. 3D weak maximum principle (`PDE3D.maximum_principle_E3`) between `∂N_{2η}(S₀)` and `∂B_{1/4}`
   contradicts `(8)` (`≥ c'/d²`) as `η → 0` then `d → 0`.
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Proofs.Step5Lemma3

open Filter MeasureTheory Set InnerProductSpace Phi4Critical.Model Phi4Critical.Witness
open Phi4Critical.Proofs.Analysis3D Phi4Critical.Proofs.PDE3D Phi4Critical.Proofs.Step1Transfer
open Phi4Critical.Proofs.Step3Tightness Phi4Critical.Proofs.Step4Lemma2
open scoped Topology ContDiff BigOperators Laplacian Convolution Pointwise

/-! ### 1. Radial null-set pullback, rescaled symmetries, and plane reflection geometry -/

/-- An open connected nonempty subset of `(0, 1) ⊆ ℝ` is an open interval `Ioo a b ⊆ Ioo 0 1`. -/
private lemma open_connected_subset_Ioo_eq_Ioo {C : Set ℝ}
    (hopen : IsOpen C) (hconn : IsConnected C) (hsub : C ⊆ Ioo (0 : ℝ) 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ C = Ioo a b := by
  have hne : C.Nonempty := hconn.nonempty
  have hbddB : BddBelow C := ⟨0, fun x hx => (hsub hx).1.le⟩
  have hbddA : BddAbove C := ⟨1, fun x hx => (hsub hx).2.le⟩
  let a : ℝ := sInf C
  let b : ℝ := sSup C
  have ha0 : 0 ≤ a := le_csInf hne fun x hx => (hsub hx).1.le
  have hb1 : b ≤ 1 := csSup_le hne fun x hx => (hsub hx).2.le
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  have hlt1 : a ≤ x₀ - ε / 2 := csInf_le hbddB (hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith))
  have hlt2 : x₀ + ε / 2 ≤ b := le_csSup hbddA (hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith))
  have hab : a < b := by linarith
  refine ⟨a, b, ha0, hab, hb1, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨δ, hδ, hbx⟩ := Metric.isOpen_iff.mp hopen x hx
    have h1 : a ≤ x - δ / 2 := csInf_le hbddB (hbx (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith))
    have h2 : x + δ / 2 ≤ b := le_csSup hbddA (hbx (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith))
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hax, hxb⟩
    obtain ⟨c₁, hc₁, hc₁x⟩ := (csInf_lt_iff hbddB hconn.nonempty).mp hax
    obtain ⟨c₂, hc₂, hxc₂⟩ := (lt_csSup_iff hbddA hconn.nonempty).mp hxb
    exact hconn.isPreconnected.ordConnected.out hc₁ hc₂ ⟨hc₁x.le, hxc₂.le⟩

/-- Volume of a spherical shell `{x : E3 | ‖x‖ ∈ Ioo a b}` for `0 ≤ a ≤ b ≤ 1`. -/
private lemma volume_norm_mem_Ioo_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    volume {x : E3 | ‖x‖ ∈ Ioo a b} ≤ ENNReal.ofReal (4 * Real.pi) * volume (Ioo a b) := by
  have hb0 : 0 ≤ b := ha.trans hab
  have hsub : {x : E3 | ‖x‖ ∈ Ioo a b} ⊆
      Metric.closedBall (0 : E3) b \ Metric.closedBall (0 : E3) a := by
    intro x ⟨hax, hxb⟩
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; exact hxb.le
    · rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact hax
  calc volume {x : E3 | ‖x‖ ∈ Ioo a b}
      ≤ volume (Metric.closedBall (0 : E3) b \ Metric.closedBall (0 : E3) a) :=
        measure_mono hsub
    _ = volume (Metric.closedBall (0 : E3) b) - volume (Metric.closedBall (0 : E3) a) :=
        measure_sdiff (Metric.closedBall_subset_closedBall hab)
          Metric.isClosed_closedBall.nullMeasurableSet
          (measure_closedBall_lt_top (x := (0 : E3)) (r := a)).ne
    _ = ENNReal.ofReal (b ^ 3 * (Real.pi * 4 / 3)) -
          ENNReal.ofReal (a ^ 3 * (Real.pi * 4 / 3)) := by
        rw [EuclideanSpace.volume_closedBall_fin_three, EuclideanSpace.volume_closedBall_fin_three,
          ← ENNReal.ofReal_pow hb0, ← ENNReal.ofReal_pow ha,
          ← ENNReal.ofReal_mul (pow_nonneg hb0 3), ← ENNReal.ofReal_mul (pow_nonneg ha 3)]
    _ = ENNReal.ofReal (b ^ 3 * (Real.pi * 4 / 3) - a ^ 3 * (Real.pi * 4 / 3)) := by
        rw [← ENNReal.ofReal_sub _ (by positivity)]
    _ ≤ ENNReal.ofReal (4 * Real.pi * (b - a)) := by
        apply ENNReal.ofReal_le_ofReal
        have hfac : b ^ 3 * (Real.pi * 4 / 3) - a ^ 3 * (Real.pi * 4 / 3) =
            (b - a) * (b ^ 2 + b * a + a ^ 2) * (Real.pi * 4 / 3) := by ring
        have hquad : b ^ 2 + b * a + a ^ 2 ≤ 3 := by nlinarith
        rw [hfac]
        have hpi : 0 ≤ Real.pi * 4 / 3 := by positivity
        have h1 : (b - a) * (b ^ 2 + b * a + a ^ 2) ≤ (b - a) * 3 :=
          mul_le_mul_of_nonneg_left hquad (sub_nonneg.mpr hab)
        have h2 := mul_le_mul_of_nonneg_right h1 hpi
        linarith
    _ = ENNReal.ofReal (4 * Real.pi) * volume (Ioo a b) := by
        rw [Real.volume_Ioo, ENNReal.ofReal_mul (by positivity)]

/-- Pullback of a 1D a.e. equality on `(0, 1)` to a 3D a.e. equality on `ball 0 1`. -/
private lemma ae_ball_of_ae_Ioo_norm {f g : ℝ → ℝ}
    (h : ∀ᵐ t : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)), f t = g t) :
    ∀ᵐ x : E3 ∂(volume.restrict (Metric.ball (0 : E3) 1)), f ‖x‖ = g ‖x‖ := by
  let N : Set ℝ := {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ f t ≠ g t}
  have hN_sub : N ⊆ Ioo (0 : ℝ) 1 := fun _ ht => ht.1
  have hN_zero : volume N = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo] at h
    exact measure_mono_null (fun t ht => fun hf => ht.2 (hf ht.1)) h
  have hpre_le : ∀ ε : ℝ, 0 < ε → volume {x : E3 | ‖x‖ ∈ N} ≤ ENNReal.ofReal ε := by
    intro ε hε
    have h4pi : 0 < 4 * Real.pi := by positivity
    let δ : ℝ := ε / (4 * Real.pi)
    have hδ : 0 < δ := div_pos hε h4pi
    have hN_lt : volume N < ENNReal.ofReal δ := by rw [hN_zero]; exact ENNReal.ofReal_pos.mpr hδ
    obtain ⟨U, hNU, hUopen, hUvol⟩ := Set.exists_isOpen_lt_of_lt N (ENNReal.ofReal δ) hN_lt
    let U' : Set ℝ := U ∩ Ioo (0 : ℝ) 1
    have hU'open : IsOpen U' := hUopen.inter isOpen_Ioo
    have hNU' : N ⊆ U' := subset_inter hNU hN_sub
    have hU'sub : U' ⊆ Ioo (0 : ℝ) 1 := inter_subset_right
    have hU'vol : volume U' ≤ ENNReal.ofReal δ :=
      (measure_mono inter_subset_left).trans hUvol.le
    let comps : Set (Set ℝ) := {C | ∃ x ∈ U', C = connectedComponentIn U' x}
    have hcomps_count : comps.Countable := by
      have hsurj : comps ⊆ Set.image (fun q : ℚ => connectedComponentIn U' (q : ℝ))
          {q : ℚ | (q : ℝ) ∈ U'} := by
        rintro C ⟨x, hx, rfl⟩
        obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hU'open x hx
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self x hr)
        have hqU' : (q : ℝ) ∈ U' := hbr (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
        have hconn_seg : IsPreconnected (Icc (q : ℝ) x) := isPreconnected_Icc
        have hseg_sub : Icc (q : ℝ) x ⊆ U' := fun y hy => hbr (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
        have hq_mem : (q : ℝ) ∈ connectedComponentIn U' x :=
          hconn_seg.subset_connectedComponentIn (right_mem_Icc.mpr hq2.le) hseg_sub
            (left_mem_Icc.mpr hq2.le)
        exact ⟨q, hqU', (connectedComponentIn_eq hq_mem).symm⟩
      exact ((Set.to_countable _).image _).mono hsurj
    have hcomps_disj : comps.PairwiseDisjoint id := by
      rintro C₁ ⟨x₁, hx₁, rfl⟩ C₂ ⟨x₂, hx₂, rfl⟩ hne
      rw [Function.onFun, Set.disjoint_iff]
      intro z ⟨hz1, hz2⟩
      dsimp only [id] at hz1 hz2
      apply hne
      exact (connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm
    have hcomps_union : ⋃ C ∈ comps, C = U' := by
      ext x
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨C, ⟨y, hy, rfl⟩, hxC⟩
        exact connectedComponentIn_subset U' y hxC
      · intro hx
        exact ⟨connectedComponentIn U' x, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
    have hcomps_Ioo : ∀ C ∈ comps, ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ C = Ioo a b := by
      rintro C ⟨x, hx, rfl⟩
      have hCsub : connectedComponentIn U' x ⊆ Ioo (0 : ℝ) 1 :=
        (connectedComponentIn_subset U' x).trans hU'sub
      have hCopen : IsOpen (connectedComponentIn U' x) :=
        hU'open.connectedComponentIn
      have hCconn : IsConnected (connectedComponentIn U' x) :=
        ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
      exact open_connected_subset_Ioo_eq_Ioo hCopen hCconn hCsub
    have hpre_sub : {x : E3 | ‖x‖ ∈ N} ⊆ ⋃ C ∈ comps, {x : E3 | ‖x‖ ∈ C} := by
      intro x hx
      have hxU' : ‖x‖ ∈ U' := hNU' hx
      rw [← hcomps_union] at hxU'
      simpa only [mem_iUnion, mem_ofPred_eq] using hxU'
    have hsum_pre : volume {x : E3 | ‖x‖ ∈ N} ≤ ∑' C : comps, volume {x : E3 | ‖x‖ ∈ (C : Set ℝ)} := by
      have h1 : (⋃ C ∈ comps, {x : E3 | ‖x‖ ∈ C}) = ⋃ C : comps, {x : E3 | ‖x‖ ∈ (C : Set ℝ)} := by
        ext x; simp
      have : Countable comps := hcomps_count.to_subtype
      calc volume {x : E3 | ‖x‖ ∈ N}
          ≤ volume (⋃ C : comps, {x : E3 | ‖x‖ ∈ (C : Set ℝ)}) := by
            rw [← h1]; exact measure_mono hpre_sub
        _ ≤ ∑' C : comps, volume {x : E3 | ‖x‖ ∈ (C : Set ℝ)} := measure_iUnion_le _
    have hterm : ∀ C : comps,
        volume {x : E3 | ‖x‖ ∈ (C : Set ℝ)} ≤ ENNReal.ofReal (4 * Real.pi) * volume (C : Set ℝ) := by
      intro C
      obtain ⟨a, b, ha, hab, hb, hEq⟩ := hcomps_Ioo C.1 C.2
      rw [hEq]
      exact volume_norm_mem_Ioo_le ha hab.le hb
    have hsum_U' : ∑' C : comps, volume (C : Set ℝ) = volume U' := by
      have : Countable comps := hcomps_count.to_subtype
      rw [← measure_iUnion]
      · congr 1; ext x; rw [← hcomps_union]; simp
      · intro C₁ C₂ hne
        exact hcomps_disj C₁.2 C₂.2 (Subtype.coe_ne_coe.mpr hne)
      · intro C
        obtain ⟨a, b, _, _, _, hEq⟩ := hcomps_Ioo C.1 C.2
        rw [hEq]; exact measurableSet_Ioo
    calc volume {x : E3 | ‖x‖ ∈ N}
        ≤ ∑' C : comps, volume {x : E3 | ‖x‖ ∈ (C : Set ℝ)} := hsum_pre
      _ ≤ ∑' C : comps, ENNReal.ofReal (4 * Real.pi) * volume (C : Set ℝ) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal (4 * Real.pi) * ∑' C : comps, volume (C : Set ℝ) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (4 * Real.pi) * volume U' := by rw [hsum_U']
      _ ≤ ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal δ := by gcongr
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul h4pi.le]
          congr 1; dsimp [δ]; field_simp
  have hpre_zero : volume {x : E3 | ‖x‖ ∈ N} = 0 := by
    by_contra hne
    have hfin : volume {x : E3 | ‖x‖ ∈ N} ≠ ⊤ :=
      (lt_of_le_of_lt (hpre_le 1 zero_lt_one) ENNReal.ofReal_lt_top).ne
    have hpos : 0 < (volume {x : E3 | ‖x‖ ∈ N}).toReal :=
      ENNReal.toReal_pos hne hfin
    have hle := hpre_le ((volume {x : E3 | ‖x‖ ∈ N}).toReal / 2) (half_pos hpos)
    have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (half_pos hpos).le] at hle'
    linarith
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
  have hzero : volume ({(0 : E3)} : Set E3) = 0 := measure_singleton (0 : E3)
  have hunion : volume ({x : E3 | ‖x‖ ∈ N} ∪ {(0 : E3)}) = 0 :=
    measure_union_null hpre_zero hzero
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hunion
  simp only [mem_ofPred_eq, not_imp] at hx
  obtain ⟨hxB, hne⟩ := hx
  by_cases hx0 : x = 0
  · exact Or.inr hx0
  · left
    rw [Metric.mem_ball, dist_zero_right] at hxB
    exact ⟨⟨norm_pos_iff.mpr hx0, hxB⟩, hne⟩

/-- Plane reflection formula: `(planeReflection m₀ v).apply x = x - (2 * ⟨x - m₀, v⟩) • v`. -/
private lemma planeReflection_apply {m₀ v : E3} (hv : ‖v‖ = 1) (x : E3) :
    (planeReflection m₀ v).apply x = x - (2 * inner ℝ (x - m₀) v) • v := by
  unfold EuclideanMotion.apply planeReflection
  dsimp only
  rw [reflectLinear_apply hv x, inner_sub_left]
  module

/-- Plane reflection is an involution: `θ.symm.apply x = θ.apply x`. -/
private lemma planeReflection_symm_apply {m₀ v : E3} (hv : ‖v‖ = 1) (x : E3) :
    (planeReflection m₀ v).symm.apply x = (planeReflection m₀ v).apply x := by
  have hinv : (planeReflection m₀ v).apply ((planeReflection m₀ v).apply x) = x := by
    rw [planeReflection_apply hv, planeReflection_apply hv]
    have hinner : inner ℝ (x - (2 * inner ℝ (x - m₀) v) • v - m₀) v = -inner ℝ (x - m₀) v := by
      have hrew : x - (2 * inner ℝ (x - m₀) v) • v - m₀ =
          (x - m₀) - (2 * inner ℝ (x - m₀) v) • v := by abel
      rw [hrew, inner_sub_left, inner_smul_left]
      simp only [conj_trivial, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
      ring
    rw [hinner]
    module
  have hcancel : ∀ y : E3, (planeReflection m₀ v).symm.apply ((planeReflection m₀ v).apply y) = y := by
    intro y
    simp [EuclideanMotion.apply, EuclideanMotion.symm, map_add]
  conv_lhs => rw [← hinv]
  exact hcancel _

/-- `motionTest` along a plane reflection is an involution. -/
private lemma motionTest_planeReflection_invol {m₀ v : E3} (hv : ‖v‖ = 1) (f : RealTest) :
    motionTest (planeReflection m₀ v) (motionTest (planeReflection m₀ v) f) = f := by
  ext x
  rw [motionTest_apply, motionTest_apply, planeReflection_symm_apply hv,
    planeReflection_symm_apply hv]
  have hinv : (planeReflection m₀ v).apply ((planeReflection m₀ v).apply x) = x := by
    rw [← planeReflection_symm_apply hv]
    simp [EuclideanMotion.apply, EuclideanMotion.symm, map_add]
  rw [hinv]

/-- Support pullback under `dilateTest r hr`. -/
private lemma tsupport_dilateTest_subset {r : ℝ} (hr : 0 < r) (f : RealTest) :
    tsupport (dilateTest r hr f : E3 → ℝ) ⊆ (fun x : E3 => r⁻¹ • x) ⁻¹' tsupport (f : E3 → ℝ) := by
  refine closure_minimal (fun x hx => ?_)
    ((isClosed_tsupport _).preimage (continuous_const_smul r⁻¹))
  rw [Function.mem_support, dilateTest_apply] at hx
  exact subset_tsupport _ fun h0 => hx (by rw [h0, mul_zero])

/-- Support pullback under `motionTest T`. -/
private lemma tsupport_motionTest_subset (T : EuclideanMotion) (f : RealTest) :
    tsupport (motionTest T f : E3 → ℝ) ⊆ T.symm.apply ⁻¹' tsupport (f : E3 → ℝ) := by
  have hcont : Continuous T.symm.apply := by
    unfold EuclideanMotion.apply
    exact T.symm.rot.continuous.add continuous_const
  refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).preimage hcont)
  rw [Function.mem_support, motionTest_apply] at hx
  exact subset_tsupport _ hx

/-- Compact support is preserved by `motionTest T`. -/
private lemma motionTest_hasCompactSupport (T : EuclideanMotion) {f : RealTest}
    (hf : HasCompactSupport (f : E3 → ℝ)) :
    HasCompactSupport (motionTest T f : E3 → ℝ) := by
  have hcont : Continuous T.apply := T.rot.continuous.add continuous_const
  have hcomp : IsCompact (T.apply '' tsupport (f : E3 → ℝ)) := hf.isCompact.image hcont
  refine HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => ?_
  rw [Function.mem_support, motionTest_apply] at hx
  refine ⟨T.symm.apply x, subset_tsupport _ hx, ?_⟩
  simp [EuclideanMotion.apply, EuclideanMotion.symm, map_add]

/-- Commutation of `dilateTest r hr` with `motionTest T`. -/
private lemma dilateTest_motionTest (r : ℝ) (hr : 0 < r) (T : EuclideanMotion) (f : RealTest) :
    dilateTest r hr (motionTest T f) =
      motionTest { rot := T.rot, shift := r • T.shift } (dilateTest r hr f) := by
  ext x
  rw [dilateTest_apply, motionTest_apply, motionTest_apply, dilateTest_apply]
  congr 2
  change T.rot.symm (r⁻¹ • x) + -(T.rot.symm T.shift) =
    r⁻¹ • (T.rot.symm x + -(T.rot.symm (r • T.shift)))
  rw [map_smul, map_smul, smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- Euclidean invariance passes to `rescaledFieldLaw ν r hr 1`. -/
private lemma isEuclideanInvariant_rescaled {ν : FieldLaw} (hEucl : IsEuclideanInvariant ν)
    (r : ℝ) (hr : 0 < r) :
    IsEuclideanInvariant (rescaledFieldLaw ν r hr 1) := by
  intro T
  let T' : EuclideanMotion := { rot := T.rot, shift := r • T.shift }
  apply Subtype.ext
  change (Measure.map (scaleFieldMap r hr 1) ν.toMeasure).map (motionFieldMap T) =
    Measure.map (scaleFieldMap r hr 1) ν.toMeasure
  rw [Measure.map_map (motionFieldMap T).continuous.measurable
    (scaleFieldMap r hr 1).continuous.measurable]
  have hcomp : (motionFieldMap T : TemperedField → TemperedField) ∘ scaleFieldMap r hr 1 =
      (scaleFieldMap r hr 1 : TemperedField → TemperedField) ∘ motionFieldMap T' := by
    ext ξ f
    change (1 : ℝ)⁻¹ * ξ (dilateTest r hr (motionTest T.symm f)) =
      (1 : ℝ)⁻¹ * ξ (motionTest T'.symm (dilateTest r hr f))
    have hT'symm : T'.symm = { rot := T.symm.rot, shift := r • T.symm.shift } := by
      simp [T', EuclideanMotion.symm, map_smul, smul_neg]
    rw [hT'symm, dilateTest_motionTest r hr T.symm f]
  rw [hcomp, ← Measure.map_map (scaleFieldMap r hr 1).continuous.measurable
    (motionFieldMap T').continuous.measurable]
  have hT' : Measure.map (motionFieldMap T') ν.toMeasure = ν.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (hEucl T')
  rw [hT']

/-- Reflection positivity passes to `rescaledFieldLaw ν r hr 1`. -/
private lemma isReflectionPositive_rescaled {ν : FieldLaw} (hRP : IsReflectionPositive ν)
    (r : ℝ) (hr : 0 < r) :
    IsReflectionPositive (rescaledFieldLaw ν r hr 1) := by
  intro m₀ v hv P hP
  let P_dil : FieldPoly :=
    { terms := P.terms
      coeff := P.coeff
      deg := P.deg
      tests := fun k j => dilateTest r hr (P.tests k j) }
  have hP_dil_supp : P_dil.SupportedIn (openHalfSpace (r • m₀) v) := by
    intro k j
    refine ⟨dilateTest_hasCompactSupport hr (hP k j).1, fun x hx => ?_⟩
    have hmem : r⁻¹ • x ∈ openHalfSpace m₀ v := (hP k j).2 (tsupport_dilateTest_subset hr _ hx)
    change 0 < inner ℝ (x - r • m₀) v
    have hrew : x - r • m₀ = r • (r⁻¹ • x - m₀) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [hrew, inner_smul_left, conj_trivial]
    exact mul_pos hr hmem
  have hRP' := hRP (r • m₀) v hv P_dil hP_dil_supp
  unfold rescaledFieldLaw
  rw [ProbabilityMeasure.toMeasure_map]
  have hmeas : AEStronglyMeasurable
      (fun ξ : TemperedField => P.eval ξ * (P.transform (planeReflection m₀ v)).eval ξ)
      (Measure.map (scaleFieldMap r hr 1) ν.toMeasure) := by
    have hcont : ∀ Q : FieldPoly, Continuous Q.eval := fun Q => by
      unfold FieldPoly.eval
      have hterm : ∀ k : Fin Q.terms, Continuous (fun ξ : TemperedField =>
          Q.coeff k * ∏ j : Fin (Q.deg k), ξ (Q.tests k j)) := fun k => by
        refine continuous_const.mul ?_
        have hprod : ∀ s : Finset (Fin (Q.deg k)),
            Continuous (fun ξ : TemperedField => ∏ j ∈ s, ξ (Q.tests k j)) := fun s => by
          classical
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s ha ih =>
            have h1 : (fun ξ : TemperedField => ∏ j ∈ insert a s, ξ (Q.tests k j)) =
                fun ξ => ξ (Q.tests k a) * ∏ j ∈ s, ξ (Q.tests k j) := by
              ext ξ; exact Finset.prod_insert ha
            rw [h1]; exact (continuous_eval_field _).mul ih
        exact hprod Finset.univ
      have hsum : ∀ s : Finset (Fin Q.terms),
          Continuous (fun ξ : TemperedField => ∑ k ∈ s, Q.coeff k * ∏ j : Fin (Q.deg k), ξ (Q.tests k j)) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          have h1 : (fun ξ : TemperedField =>
              ∑ k ∈ insert a s, Q.coeff k * ∏ j : Fin (Q.deg k), ξ (Q.tests k j)) =
              fun ξ => (Q.coeff a * ∏ j : Fin (Q.deg a), ξ (Q.tests a j)) +
                ∑ k ∈ s, Q.coeff k * ∏ j : Fin (Q.deg k), ξ (Q.tests k j) := by
            ext ξ; exact Finset.sum_insert ha
          rw [h1]; exact (hterm a).add ih
      exact hsum Finset.univ
    exact ((hcont P).mul (hcont (P.transform (planeReflection m₀ v)))).aestronglyMeasurable
  rw [integral_map (scaleFieldMap r hr 1).continuous.measurable.aemeasurable hmeas]
  have hfn : (fun ξ : TemperedField =>
      P.eval (scaleFieldMap r hr 1 ξ) *
        (P.transform (planeReflection m₀ v)).eval (scaleFieldMap r hr 1 ξ)) =
      fun ξ : TemperedField =>
        P_dil.eval ξ * (P_dil.transform (planeReflection (r • m₀) v)).eval ξ := by
    ext ξ
    congr 1
    · unfold FieldPoly.eval
      simp only [P_dil, scaleFieldMap_apply, inv_one, one_mul]
    · unfold FieldPoly.eval FieldPoly.transform
      simp only [P_dil, scaleFieldMap_apply, inv_one, one_mul]
      refine Finset.sum_congr rfl fun k _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
      have heq : dilateTest r hr (motionTest (planeReflection m₀ v) (P.tests k j)) =
          motionTest (planeReflection (r • m₀) v) (dilateTest r hr (P.tests k j)) := by
        rw [dilateTest_motionTest]
        congr 1
        congr 1
        unfold planeReflection
        rw [EuclideanMotion.mk.injEq]
        refine ⟨rfl, ?_⟩
        simp only [inner_smul_left, conj_trivial, smul_smul]
        congr 1
        ring
      exact congrArg ξ heq
  rw [hfn]
  exact hRP'

/-! ### 2. Higher-moment integrability under `ν`, shifted profiles, and Coulomb covariance -/

/-- Every even moment `(ξ f)^(2p)` of a compactly supported test `f` is integrable under `ν`. -/
private lemma integrable_even_pow_of_accum
    (S : Phi4Setup) (st1 : Step1Result S)
    {ν : FieldLaw} {R : ℕ → ℝ} (hR : ∀ j, 1 ≤ R j)
    (htend : Tendsto
      (fun j => rescaledFieldLaw S.criticalLaw (R j)
        (lt_of_lt_of_le zero_lt_one (hR j)) (Real.sqrt (cubeAverage st1.G (R j))))
      atTop (𝓝 ν))
    (data : AccumLimitData S st1 ν R hR)
    {f : RealTest} (hf : HasCompactSupport (f : E3 → ℝ)) (p : ℕ) :
    Integrable (fun ξ : TemperedField => (ξ f) ^ (2 * p)) ν.toMeasure := by
  have hnonneg : ∀ (g : RealTest), HasCompactSupport (g : E3 → ℝ) → (∀ x, 0 ≤ g x) →
      Integrable (fun ξ : TemperedField => (ξ g) ^ (2 * p)) ν.toMeasure := by
    intro g hg_supp hg_nn
    let s : ℕ → ℝ := fun j => Real.sqrt (cubeAverage st1.G (R j))
    let μj (j : ℕ) : FieldLaw :=
      rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (s j)
    let P2 : FieldPoly :=
      { terms := 1
        coeff := fun _ => 1
        deg := fun _ => 2
        tests := fun _ _ => g }
    have hP2_eval : ∀ ξ : TemperedField, P2.eval ξ = (ξ g) ^ 2 := fun ξ => by
      unfold FieldPoly.eval
      simp [P2, sq]
    have hvar_tend : Tendsto (fun j => fieldVar (μj j) g) atTop
        (𝓝 (∫ ξ : TemperedField, (ξ g) ^ 2 ∂ν.toMeasure)) := by
      have hm := data.hmoment_tendsto P2 (fun _ _ => hg_supp)
      simp_rw [hP2_eval] at hm
      refine hm.congr fun j => ?_
      unfold fieldVar fieldCov μj
      simp only [fieldMean_rescaled, st1.hmean_zero, mul_zero, sub_zero, sq]
      rfl
    obtain ⟨M, hM⟩ := hvar_tend.isBoundedUnder_le
    let M0 : ℝ := max M 0
    have hM0 : 0 ≤ M0 := le_max_right _ _
    have hvar_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, fieldVar (μj j) g ≤ B := by
      rw [eventually_map, eventually_atTop] at hM
      obtain ⟨N, hN⟩ := hM
      refine ⟨max M0 (∑ j ∈ Finset.range N, |fieldVar (μj j) g|),
        le_trans hM0 (le_max_left _ _), fun j => ?_⟩
      by_cases hj : N ≤ j
      · exact ((hN j hj).trans (le_max_left M 0)).trans (le_max_left _ _)
      · push Not at hj
        have hmem : j ∈ Finset.range N := Finset.mem_range.mpr hj
        exact ((le_abs_self _).trans
          (Finset.single_le_sum (f := fun i => |fieldVar (μj i) g|)
            (fun i _ => abs_nonneg _) hmem)).trans (le_max_right _ _)
    obtain ⟨B, hB0, hB⟩ := hvar_bdd
    let C : ℝ := (Nat.doubleFactorial (2 * p - 1) : ℝ) * B ^ p
    have hC0 : 0 ≤ C := by positivity
    have hL2_j : ∀ j : ℕ,
        Integrable (fun ξ : TemperedField => ((ξ g) ^ p) ^ 2) (μj j).toMeasure ∧
        ∫ ξ : TemperedField, ((ξ g) ^ p) ^ 2 ∂(μj j).toMeasure ≤ C := by
      intro j
      have hpos : 0 < R j := lt_of_lt_of_le zero_lt_one (hR j)
      have hpow_eq : (fun ξ : TemperedField => ((ξ g) ^ p) ^ 2) = fun ξ => (ξ g) ^ (2 * p) := by
        ext ξ; rw [← pow_mul, mul_comm]
      rw [hpow_eq]
      have hmem2p : MemLp (fun ξ : TemperedField => ξ g) (2 * p : ℕ) (μj j).toMeasure :=
        memLp_rescaled hpos (st1.hmemLp (2 * p) _)
      have hint2p : Integrable (fun ξ : TemperedField => (ξ g) ^ (2 * p)) (μj j).toMeasure := by
        rcases Nat.eq_zero_or_pos p with rfl | hp
        · simp
        · have h1 := hmem2p.integrable_norm_pow (Nat.mul_ne_zero (by norm_num) hp.ne')
          refine h1.mono' ((continuous_eval_field g).pow (2 * p)).aestronglyMeasurable
            (Eventually.of_forall fun ξ => ?_)
          simp [Real.norm_eq_abs]
      refine ⟨hint2p, ?_⟩
      have hmap : (∫ ξ : TemperedField, (ξ g) ^ (2 * p) ∂(μj j).toMeasure) =
          ((s j)⁻¹ ^ 2) ^ p * ∫ ξ : TemperedField,
            (ξ (dilateTest (R j) hpos g)) ^ (2 * p) ∂S.criticalLaw.toMeasure := by
        unfold μj rescaledFieldLaw
        rw [ProbabilityMeasure.toMeasure_map]
        have hmeas_p : AEStronglyMeasurable (fun ξ : TemperedField => (ξ g) ^ (2 * p))
            (Measure.map (scaleFieldMap (R j) hpos (s j)) S.criticalLaw.toMeasure) :=
          ((continuous_eval_field g).pow (2 * p)).aestronglyMeasurable
        rw [integral_map (scaleFieldMap (R j) hpos (s j)).continuous.measurable.aemeasurable hmeas_p]
        have hfn : (fun ξ : TemperedField => (scaleFieldMap (R j) hpos (s j) ξ g) ^ (2 * p)) =
            fun ξ => ((s j)⁻¹ ^ 2) ^ p * (ξ (dilateTest (R j) hpos g)) ^ (2 * p) := by
          ext ξ; simp only [scaleFieldMap_apply, mul_pow, ← pow_mul]
        rw [hfn, integral_const_mul]
      rw [hmap]
      have hwick := st1.hwick_cont p (dilateTest (R j) hpos g) (dilateTest_nonneg hpos hg_nn)
      have hvar_eq : fieldVar (μj j) g = (s j)⁻¹ ^ 2 * fieldVar S.criticalLaw (dilateTest (R j) hpos g) :=
        fieldVar_rescaled st1.hmean_zero (R j) hpos (s j) g
      calc ((s j)⁻¹ ^ 2) ^ p * ∫ ξ, (ξ (dilateTest (R j) hpos g)) ^ (2 * p) ∂S.criticalLaw.toMeasure
          ≤ ((s j)⁻¹ ^ 2) ^ p * ((Nat.doubleFactorial (2 * p - 1) : ℝ) *
              (fieldVar S.criticalLaw (dilateTest (R j) hpos g)) ^ p) :=
            mul_le_mul_of_nonneg_left hwick (by positivity)
        _ = (Nat.doubleFactorial (2 * p - 1) : ℝ) * (fieldVar (μj j) g) ^ p := by
            rw [hvar_eq, mul_pow]; ring
        _ ≤ (Nat.doubleFactorial (2 * p - 1) : ℝ) * B ^ p := by
            gcongr
            · unfold μj fieldVar fieldCov
              simp only [fieldMean_rescaled, st1.hmean_zero, mul_zero, sub_zero]
              exact integral_nonneg fun ξ => mul_self_nonneg _
            · exact hB j
    have hweak : ∀ Φ : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun j => ∫ ξ, Φ ((ξ g) ^ p) ∂(μj j).toMeasure) atTop
          (𝓝 (∫ ξ, Φ ((ξ g) ^ p) ∂ν.toMeasure)) := fun Φ =>
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend)
        (Φ.compContinuous ⟨fun ξ : TemperedField => (ξ g) ^ p, (continuous_eval_field g).pow p⟩)
    have hres := tendsto_integral_of_uniform_L2
      (μ_n := fun j => (μj j).toMeasure) (μ := ν.toMeasure)
      (X_n := fun _ ξ => (ξ g) ^ p) (X := fun ξ => (ξ g) ^ p) hC0
      (fun _ => ((continuous_eval_field g).pow p).measurable)
      ((continuous_eval_field g).pow p).measurable
      (fun j => (hL2_j j).1) (fun j => (hL2_j j).2) hweak
    have hpow_eq : (fun ξ : TemperedField => ((ξ g) ^ p) ^ 2) = fun ξ => (ξ g) ^ (2 * p) := by
      ext ξ; rw [← pow_mul, mul_comm]
    simpa only [hpow_eq] using hres.2.1
  obtain ⟨g₁, g₂, hg₁s, hg₂s, hg₁nn, hg₂nn, rfl⟩ := exists_smooth_nonneg_split f hf
  have h1 := hnonneg g₁ hg₁s hg₁nn
  have h2 := hnonneg g₂ hg₂s hg₂nn
  refine ((h1.add h2).const_mul ((2 : ℝ) ^ (2 * p))).mono'
    ((continuous_eval_field (g₁ - g₂)).pow (2 * p)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  change ‖(ξ (g₁ - g₂)) ^ (2 * p)‖ ≤ (2 : ℝ) ^ (2 * p) * ((ξ g₁) ^ (2 * p) + (ξ g₂) ^ (2 * p))
  rw [map_sub, Real.norm_eq_abs, abs_pow]
  have hab : |ξ g₁ - ξ g₂| ≤ 2 * max |ξ g₁| |ξ g₂| := by
    have htri := abs_sub (ξ g₁) (ξ g₂)
    linarith [le_max_left |ξ g₁| |ξ g₂|, le_max_right |ξ g₁| |ξ g₂|]
  have hmax : (max |ξ g₁| |ξ g₂|) ^ (2 * p) ≤ (ξ g₁) ^ (2 * p) + (ξ g₂) ^ (2 * p) := by
    rcases le_total |ξ g₁| |ξ g₂| with hle | hle
    · rw [max_eq_right hle, Even.pow_abs (even_two_mul p)]
      linarith [Even.pow_nonneg (even_two_mul p) (ξ g₁)]
    · rw [max_eq_left hle, Even.pow_abs (even_two_mul p)]
      linarith [Even.pow_nonneg (even_two_mul p) (ξ g₂)]
  calc |ξ g₁ - ξ g₂| ^ (2 * p)
      ≤ (2 * max |ξ g₁| |ξ g₂|) ^ (2 * p) := pow_le_pow_left₀ (abs_nonneg _) hab (2 * p)
    _ = (2 : ℝ) ^ (2 * p) * (max |ξ g₁| |ξ g₂|) ^ (2 * p) := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ (2 * p) * ((ξ g₁) ^ (2 * p) + (ξ g₂) ^ (2 * p)) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)

/-- Products of 4 or 6 compactly supported smeared fields are integrable under a field law
with finite even moments. -/
private lemma integrable_mul4_of_even_pow {μ : FieldLaw}
    (hpow : ∀ f : RealTest, HasCompactSupport (f : E3 → ℝ) → ∀ p : ℕ,
      Integrable (fun ξ : TemperedField => (ξ f) ^ (2 * p)) μ.toMeasure)
    {f₁ f₂ f₃ f₄ : RealTest}
    (h₁ : HasCompactSupport (f₁ : E3 → ℝ)) (h₂ : HasCompactSupport (f₂ : E3 → ℝ))
    (h₃ : HasCompactSupport (f₃ : E3 → ℝ)) (h₄ : HasCompactSupport (f₄ : E3 → ℝ)) :
    Integrable (fun ξ : TemperedField => ξ f₁ * ξ f₂ * ξ f₃ * ξ f₄) μ.toMeasure := by
  have hint := (((hpow f₁ h₁ 2).add (hpow f₂ h₂ 2)).add (hpow f₃ h₃ 2)).add (hpow f₄ h₄ 2)
  refine hint.mono' ((((continuous_eval_field f₁).mul (continuous_eval_field f₂)).mul
    (continuous_eval_field f₃)).mul (continuous_eval_field f₄)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  change ‖ξ f₁ * ξ f₂ * ξ f₃ * ξ f₄‖ ≤
    (ξ f₁) ^ 4 + (ξ f₂) ^ 4 + (ξ f₃) ^ 4 + (ξ f₄) ^ 4
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  have h12 : |ξ f₁| * |ξ f₂| ≤ ((ξ f₁) ^ 2 + (ξ f₂) ^ 2) / 2 := by
    have := sq_nonneg (|ξ f₁| - |ξ f₂|); nlinarith [sq_abs (ξ f₁), sq_abs (ξ f₂)]
  have h34 : |ξ f₃| * |ξ f₄| ≤ ((ξ f₃) ^ 2 + (ξ f₄) ^ 2) / 2 := by
    have := sq_nonneg (|ξ f₃| - |ξ f₄|); nlinarith [sq_abs (ξ f₃), sq_abs (ξ f₄)]
  have hmul : (|ξ f₁| * |ξ f₂|) * (|ξ f₃| * |ξ f₄|) ≤
      (((ξ f₁) ^ 2 + (ξ f₂) ^ 2) / 2) * (((ξ f₃) ^ 2 + (ξ f₄) ^ 2) / 2) :=
    mul_le_mul h12 h34 (by positivity) (by positivity)
  have hsq1 : ((ξ f₁) ^ 2 + (ξ f₂) ^ 2) ^ 2 ≤ 2 * ((ξ f₁) ^ 4 + (ξ f₂) ^ 4) := by
    have := sq_nonneg ((ξ f₁) ^ 2 - (ξ f₂) ^ 2); nlinarith
  have hsq2 : ((ξ f₃) ^ 2 + (ξ f₄) ^ 2) ^ 2 ≤ 2 * ((ξ f₃) ^ 4 + (ξ f₄) ^ 4) := by
    have := sq_nonneg ((ξ f₃) ^ 2 - (ξ f₄) ^ 2); nlinarith
  have hcross : ((ξ f₁) ^ 2 + (ξ f₂) ^ 2) * ((ξ f₃) ^ 2 + (ξ f₄) ^ 2) ≤
      (((ξ f₁) ^ 2 + (ξ f₂) ^ 2) ^ 2 + ((ξ f₃) ^ 2 + (ξ f₄) ^ 2) ^ 2) / 2 := by
    have := sq_nonneg (((ξ f₁) ^ 2 + (ξ f₂) ^ 2) - ((ξ f₃) ^ 2 + (ξ f₄) ^ 2)); nlinarith
  nlinarith

private lemma integrable_mul6_of_even_pow {μ : FieldLaw}
    (hpow : ∀ f : RealTest, HasCompactSupport (f : E3 → ℝ) → ∀ p : ℕ,
      Integrable (fun ξ : TemperedField => (ξ f) ^ (2 * p)) μ.toMeasure)
    {f₁ f₂ f₃ f₄ f₅ f₆ : RealTest}
    (h₁ : HasCompactSupport (f₁ : E3 → ℝ)) (h₂ : HasCompactSupport (f₂ : E3 → ℝ))
    (h₃ : HasCompactSupport (f₃ : E3 → ℝ)) (h₄ : HasCompactSupport (f₄ : E3 → ℝ))
    (h₅ : HasCompactSupport (f₅ : E3 → ℝ)) (h₆ : HasCompactSupport (f₆ : E3 → ℝ)) :
    Integrable (fun ξ : TemperedField => ξ f₁ * ξ f₂ * ξ f₃ * (ξ f₄ * ξ f₅ * ξ f₆)) μ.toMeasure := by
  have hint := (((((hpow f₁ h₁ 3).add (hpow f₂ h₂ 3)).add (hpow f₃ h₃ 3)).add
    (hpow f₄ h₄ 3)).add (hpow f₅ h₅ 3)).add (hpow f₆ h₆ 3)
  refine hint.mono' (((((continuous_eval_field f₁).mul (continuous_eval_field f₂)).mul
    (continuous_eval_field f₃)).mul (((continuous_eval_field f₄).mul
      (continuous_eval_field f₅)).mul (continuous_eval_field f₆)))).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  change ‖ξ f₁ * ξ f₂ * ξ f₃ * (ξ f₄ * ξ f₅ * ξ f₆)‖ ≤
    (ξ f₁) ^ 6 + (ξ f₂) ^ 6 + (ξ f₃) ^ 6 + (ξ f₄) ^ 6 + (ξ f₅) ^ 6 + (ξ f₆) ^ 6
  rw [Real.norm_eq_abs]
  let M : ℝ := max |ξ f₁| (max |ξ f₂| (max |ξ f₃| (max |ξ f₄| (max |ξ f₅| |ξ f₆|))))
  have hM1 : |ξ f₁| ≤ M := le_max_left _ _
  have hM2 : |ξ f₂| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : |ξ f₃| ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM4 : |ξ f₄| ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hM5 : |ξ f₅| ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hM6 : |ξ f₆| ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hMnn : 0 ≤ M := (abs_nonneg _).trans hM1
  have hprod : |ξ f₁ * ξ f₂ * ξ f₃ * (ξ f₄ * ξ f₅ * ξ f₆)| ≤ M ^ 6 := by
    simp only [abs_mul]
    have h12 : |ξ f₁| * |ξ f₂| ≤ M * M := mul_le_mul hM1 hM2 (abs_nonneg _) hMnn
    have h123 : |ξ f₁| * |ξ f₂| * |ξ f₃| ≤ M * M * M :=
      mul_le_mul h12 hM3 (abs_nonneg _) (mul_nonneg hMnn hMnn)
    have h45 : |ξ f₄| * |ξ f₅| ≤ M * M := mul_le_mul hM4 hM5 (abs_nonneg _) hMnn
    have h456 : |ξ f₄| * |ξ f₅| * |ξ f₆| ≤ M * M * M :=
      mul_le_mul h45 hM6 (abs_nonneg _) (mul_nonneg hMnn hMnn)
    have hall := mul_le_mul h123 h456 (by positivity) (by positivity)
    linarith [show M * M * M * (M * M * M) = M ^ 6 by ring]
  have hM6 : M ^ 6 ≤ (ξ f₁) ^ 6 + (ξ f₂) ^ 6 + (ξ f₃) ^ 6 + (ξ f₄) ^ 6 + (ξ f₅) ^ 6 + (ξ f₆) ^ 6 := by
    have hnn : ∀ x : ℝ, 0 ≤ x ^ 6 := fun x => Even.pow_nonneg (by decide) x
    have hmem : M = |ξ f₁| ∨ M = |ξ f₂| ∨ M = |ξ f₃| ∨ M = |ξ f₄| ∨ M = |ξ f₅| ∨ M = |ξ f₆| := by
      dsimp [M]
      rcases max_choice |ξ f₁| _ with h | h
      · exact Or.inl h
      · rw [h]; rcases max_choice |ξ f₂| _ with h | h
        · exact Or.inr (Or.inl h)
        · rw [h]; rcases max_choice |ξ f₃| _ with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · rw [h]; rcases max_choice |ξ f₄| _ with h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · rw [h]; rcases max_choice |ξ f₅| |ξ f₆| with h | h
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    rcases hmem with h | h | h | h | h | h <;>
      rw [h, Even.pow_abs (by decide)] <;>
      linarith [hnn (ξ f₁), hnn (ξ f₂), hnn (ξ f₃), hnn (ξ f₄), hnn (ξ f₅), hnn (ξ f₆)]
  exact hprod.trans hM6

/-- Smooth probability profile supported strictly inside `Metric.ball c r`. -/
private def shiftedProfile (c : E3) (r : ℝ) (hr : 0 < r) : RealTest :=
  translateTest (-c) (dilateTest (r / 2) (half_pos hr) standardProfile)

private lemma shiftedProfile_apply (c : E3) (r : ℝ) (hr : 0 < r) (x : E3) :
    shiftedProfile c r hr x = dilateTest (r / 2) (half_pos hr) standardProfile (x - c) := by
  change dilateTest (r / 2) (half_pos hr) standardProfile (x + (-c)) = _
  rw [sub_eq_add_neg]

private lemma shiftedProfile_tsupport_subset (c : E3) (r : ℝ) (hr : 0 < r) :
    tsupport (shiftedProfile c r hr : E3 → ℝ) ⊆ Metric.ball c r := by
  have hclosed : tsupport (shiftedProfile c r hr : E3 → ℝ) ⊆ Metric.closedBall c (r / 2) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Function.mem_support, shiftedProfile_apply, dilateTest_apply] at hx
    have hsp : standardProfile ((r / 2)⁻¹ • (x - c)) ≠ 0 := fun h0 => hx (by rw [h0, mul_zero])
    have hb : (unitBump : E3 → ℝ) ((r / 2)⁻¹ • (x - c)) ≠ 0 := fun h0 => hsp <| by
      change (∫ y : E3, (unitBump : E3 → ℝ) y)⁻¹ * (unitBump : E3 → ℝ) _ = 0
      rw [h0, mul_zero]
    have hmem : ‖(r / 2)⁻¹ • (x - c)‖ ≤ 1 := by
      by_contra hlt
      push Not at hlt
      exact hb (unitBump.zero_of_le_dist (by simpa [unitBump, dist_zero_right] using hlt.le))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (half_pos hr).le)] at hmem
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := mul_le_mul_of_nonneg_left hmem (half_pos hr).le
    rwa [← mul_assoc, mul_inv_cancel₀ (half_pos hr).ne', one_mul, mul_one] at h1
  exact hclosed.trans (Metric.closedBall_subset_ball (by linarith))

private lemma shiftedProfile_isProfile (c : E3) (r : ℝ) (hr : 0 < r) :
    IsProfile (shiftedProfile c r hr) := by
  have hdil := dilateTest_isProfile (half_pos hr) standardProfile_isProfile
  refine ⟨?_, ?_, ?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r)
      ((subset_tsupport _).trans ((shiftedProfile_tsupport_subset c r hr).trans
        Metric.ball_subset_closedBall))
  · intro x; rw [shiftedProfile_apply]; exact hdil.2.1 _
  · have hfn : (fun x : E3 => shiftedProfile c r hr x) =
        fun x => dilateTest (r / 2) (half_pos hr) standardProfile (x + (-c)) := by
      ext x; rw [shiftedProfile_apply, sub_eq_add_neg]
    rw [hfn, integral_add_right_eq_self, hdil.2.2]

/-- When `tsupport f` and `tsupport h` are at mutual distance `< 1` and `k₁ ‖z‖ = a₁ / ‖z‖`
a.e. on `ball 0 1`, `fieldCov μ f h = ∫ x, ∫ y, f x * h y * (a₁ / ‖x - y‖)`. -/
private lemma fieldCov_eq_inv_norm_of_dist_lt_one {μ : FieldLaw} {k₁ : ℝ → ℝ} {a₁ : ℝ}
    (hrep : RepresentsCovDensity μ (fun x => k₁ ‖x‖))
    (hae : ∀ᵐ z : E3 ∂(volume.restrict (Metric.ball (0 : E3) 1)), k₁ ‖z‖ = a₁ / ‖z‖)
    {f h : RealTest}
    (hdist : ∀ x ∈ tsupport (f : E3 → ℝ), ∀ y ∈ tsupport (h : E3 → ℝ), ‖x - y‖ < 1) :
    fieldCov μ f h = ∫ x : E3, ∫ y : E3, f x * h y * (a₁ / ‖x - y‖) := by
  rw [hrep.2 f h]
  congr 1; ext x
  by_cases hx : x ∈ tsupport (f : E3 → ℝ)
  · have hae' : ∀ᵐ z : E3 ∂volume, z ∈ Metric.ball (0 : E3) 1 → k₁ ‖z‖ = a₁ / ‖z‖ :=
      (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hae
    have hmp : MeasurePreserving (fun y : E3 => x - y) volume volume := by
      have h1 : (fun y : E3 => x - y) = (fun z : E3 => x + z) ∘ (fun y : E3 => -y) := by
        ext y; simp [sub_eq_add_neg]
      rw [h1]
      exact (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
    have hae_y : ∀ᵐ y : E3 ∂volume, x - y ∈ Metric.ball (0 : E3) 1 → k₁ ‖x - y‖ = a₁ / ‖x - y‖ :=
      hmp.quasiMeasurePreserving.ae hae'
    refine integral_congr_ae (hae_y.mono fun y hy => ?_)
    dsimp only
    by_cases hyh : y ∈ tsupport (h : E3 → ℝ)
    · have hmem : x - y ∈ Metric.ball (0 : E3) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; exact hdist x hx y hyh
      rw [hy hmem]
    · simp [image_eq_zero_of_notMem_tsupport hyh]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Upper bound on `fieldCov μ f h` for nonnegative tests separated by `δ ≤ ‖x - y‖ < 1`. -/
private lemma fieldCov_le_of_dist_bounds {μ : FieldLaw} {k₁ : ℝ → ℝ} {a₁ δ : ℝ}
    (ha₁ : 0 < a₁) (hδ : 0 < δ)
    (hrep : RepresentsCovDensity μ (fun x => k₁ ‖x‖))
    (hae : ∀ᵐ z : E3 ∂(volume.restrict (Metric.ball (0 : E3) 1)), k₁ ‖z‖ = a₁ / ‖z‖)
    {f h : RealTest} (hf : ∀ x, 0 ≤ f x) (hh : ∀ y, 0 ≤ h y)
    (hdist : ∀ x ∈ tsupport (f : E3 → ℝ), ∀ y ∈ tsupport (h : E3 → ℝ),
      δ ≤ ‖x - y‖ ∧ ‖x - y‖ < 1) :
    fieldCov μ f h ≤ (a₁ / δ) * (∫ x : E3, f x) * (∫ y : E3, h y) := by
  rw [fieldCov_eq_inv_norm_of_dist_lt_one hrep hae (fun x hx y hy => (hdist x hx y hy).2)]
  have hinner : ∀ x : E3,
      (∫ y : E3, f x * h y * (a₁ / ‖x - y‖)) ≤ (a₁ / δ) * f x * ∫ y : E3, h y := by
    intro x
    by_cases hx : x ∈ tsupport (f : E3 → ℝ)
    · have hpt : ∀ y : E3, f x * h y * (a₁ / ‖x - y‖) ≤ ((a₁ / δ) * f x) * h y := fun y => by
        by_cases hy : y ∈ tsupport (h : E3 → ℝ)
        · have hle : a₁ / ‖x - y‖ ≤ a₁ / δ :=
            div_le_div_of_nonneg_left ha₁.le hδ (hdist x hx y hy).1
          have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg (hf x) (hh y))
          linarith
        · simp [image_eq_zero_of_notMem_tsupport hy]
      have hmeas_y : AEStronglyMeasurable (fun y : E3 => f x * h y * (a₁ / ‖x - y‖)) volume :=
        ((aestronglyMeasurable_const.mul h.continuous.aestronglyMeasurable).mul
          (measurable_const.div ((measurable_const.sub measurable_id).norm)).aestronglyMeasurable)
      have hint_y : Integrable (fun y : E3 => f x * h y * (a₁ / ‖x - y‖)) volume := by
        refine (h.integrable.const_mul ((a₁ / δ) * f x)).mono' hmeas_y (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hf x) (hh y)) (div_nonneg ha₁.le (norm_nonneg _)))]
        exact hpt y
      calc ∫ y : E3, f x * h y * (a₁ / ‖x - y‖)
          ≤ ∫ y : E3, ((a₁ / δ) * f x) * h y :=
            integral_mono hint_y (h.integrable.const_mul _) hpt
        _ = (a₁ / δ) * f x * ∫ y : E3, h y := integral_const_mul _ _
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hmeas_x : AEStronglyMeasurable (fun x : E3 => ∫ y : E3, f x * h y * (a₁ / ‖x - y‖)) volume := by
    have hmeas_prod : Measurable (fun p : E3 × E3 => f p.1 * h p.2 * (a₁ / ‖p.1 - p.2‖)) :=
      ((f.continuous.measurable.comp measurable_fst).mul (h.continuous.measurable.comp measurable_snd)).mul
        (measurable_const.div ((measurable_fst.sub measurable_snd).norm))
    exact hmeas_prod.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have hint_x : Integrable (fun x : E3 => ∫ y : E3, f x * h y * (a₁ / ‖x - y‖)) volume := by
    refine ((f.integrable.const_mul (a₁ / δ)).mul_const (∫ y : E3, h y)).mono' hmeas_x
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun y =>
      mul_nonneg (mul_nonneg (hf x) (hh y)) (div_nonneg ha₁.le (norm_nonneg _)))]
    exact hinner x
  calc ∫ x : E3, ∫ y : E3, f x * h y * (a₁ / ‖x - y‖)
      ≤ ∫ x : E3, (a₁ / δ) * f x * ∫ y : E3, h y :=
        integral_mono hint_x ((f.integrable.const_mul (a₁ / δ)).mul_const _) hinner
    _ = (a₁ / δ) * (∫ x : E3, f x) * ∫ y : E3, h y := by
        rw [integral_mul_const, integral_const_mul]

/-! ### 3. Integration by parts for `Δ` on `ℝ³` and vanishing against `‖x - y‖⁻¹` -/

/-- Directional derivative along a standard basis vector integrates to `0` for `C¹` compactly
supported functions on `ℝ³`. -/
private lemma integral_fderiv_basis_eq_zero {w : E3 → ℝ}
    (hw : ContDiff ℝ 1 w) (hws : HasCompactSupport w) (i : Fin 3) :
    ∫ x : E3, fderiv ℝ w x (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0 := by
  let e : E3 := EuclideanSpace.basisFun (Fin 3) ℝ i
  let g : E3 → ℝ := fun x => fderiv ℝ w x e
  have hg_cont : Continuous g :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg_supp : HasCompactSupport g :=
    (hws.fderiv ℝ).mono fun x hx => fun h0 => hx (by dsimp [g]; rw [h0]; simp)
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  obtain ⟨R, hR⟩ := hws.isCompact.isBounded.subset_closedBall (0 : E3)
  let R₁ : ℝ := max R 0 + 1
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; linarith [le_max_right R 0]
  let eqv1 : E3 ≃ᵐ (Fin 3 → ℝ) :=
    { toFun := WithLp.ofLp
      invFun := WithLp.toLp 2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).measurable
      measurable_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable }
  let eqv2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  let eqv : E3 ≃ᵐ ℝ × (Fin 2 → ℝ) := eqv1.trans eqv2
  have hmp : MeasurePreserving eqv volume (volume.prod volume) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).comp
      (PiLp.volume_preserving_ofLp (Fin 3))
  have hmp_symm : MeasurePreserving eqv.symm (volume.prod volume) volume := hmp.symm
  rw [← hmp_symm.integral_comp' (g := g)]
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => g (eqv.symm p)) (volume.prod volume) :=
    hmp_symm.integrable_comp_of_integrable hg_int
  rw [integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  -- Slice φ(t) = w (eqv.symm (t, y))
  let slice : ℝ → E3 := fun t => eqv.symm (t, y)
  have hslice_add : ∀ t s : ℝ, slice (t + s) = slice t + s • e := by
    intro t s
    ext j
    change (i.insertNth (α := fun _ : Fin 3 => ℝ) (t + s) y) j =
      (i.insertNth (α := fun _ : Fin 3 => ℝ) t y) j + s * e j
    rcases eq_or_ne j i with rfl | hji
    · simp [e]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      simp [e, Fin.succAbove_ne]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => w (slice s)) (g (slice t)) t := by
    intro t
    have hline : HasDerivAt slice e t := by
      have h1 : HasDerivAt (fun s : ℝ => slice t + (s - t) • e) e t := by
        simpa [one_smul] using (((hasDerivAt_id t).sub_const t).smul_const e).const_add (slice t)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [← hslice_add t (s - t), add_sub_cancel]
    exact (hw.differentiable one_ne_zero (slice t)).hasFDerivAt.comp_hasDerivAt t hline
  have hzero_out : ∀ t : ℝ, R₁ ≤ |t| → w (slice t) = 0 ∧ g (slice t) = 0 := by
    intro t ht
    have hnorm : R < ‖slice t‖ := by
      have hcoord : |t| ≤ ‖slice t‖ := by
        have hci : |(slice t) i| ≤ ‖slice t‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (slice t) i
        have hval : (slice t) i = t := by
          change (i.insertNth (α := fun _ : Fin 3 => ℝ) t y) i = t; simp
        rwa [hval] at hci
      dsimp [R₁] at ht
      linarith [le_max_left R 0]
    have hnot : slice t ∉ tsupport w := fun hm => by
      have := Metric.mem_closedBall.mp (hR hm)
      rw [dist_zero_right] at this
      linarith
    have hnot_g : slice t ∉ tsupport g := fun hm =>
      hnot ((tsupport_fderiv_subset ℝ : tsupport (fderiv ℝ w) ⊆ tsupport w)
        (closure_mono (fun z hz => by
          rw [Function.mem_support] at hz ⊢
          intro h0; exact hz (by dsimp [g]; rw [h0]; simp)) hm))
    exact ⟨image_eq_zero_of_notMem_tsupport hnot, image_eq_zero_of_notMem_tsupport hnot_g⟩
  have hIoc_eq : ∫ t : ℝ, g (slice t) = ∫ t in (-R₁)..R₁, g (slice t) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases ht : t ∈ Ioc (-R₁) R₁
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      have hge : R₁ ≤ |t| := by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact (hzero_out t hge).2
  change ∫ t : ℝ, g (slice t) = 0
  rw [hIoc_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)]
  · rw [(hzero_out R₁ (by rw [abs_of_pos hR₁_pos])).1,
      (hzero_out (-R₁) (by rw [abs_neg, abs_of_pos hR₁_pos])).1, sub_self]
  · exact (hg_cont.comp (by
      have hslice_eq : slice = fun t : ℝ => slice 0 + t • e :=
        funext fun t => by simpa using hslice_add 0 t
      rw [hslice_eq]
      exact continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _

/-- First-order integration by parts along a basis vector on `ℝ³`. -/
private lemma integral_fderiv_mul_eq_neg {u v : E3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hus : HasCompactSupport u)
    (hv : ContDiff ℝ 1 v) (hvs : HasCompactSupport v) (i : Fin 3) :
    ∫ x : E3, fderiv ℝ u x (EuclideanSpace.basisFun (Fin 3) ℝ i) * v x =
      -∫ x : E3, u x * fderiv ℝ v x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  let e : E3 := EuclideanSpace.basisFun (Fin 3) ℝ i
  have h0 := integral_fderiv_basis_eq_zero (hu.mul hv) (hus.mul_right) i
  have hprod : ∀ x : E3, fderiv ℝ (fun z => u z * v z) x e =
      fderiv ℝ u x e * v x + u x * fderiv ℝ v x e := by
    intro x
    have hdu := (hu.differentiable one_ne_zero x).hasFDerivAt
    have hdv := (hv.differentiable one_ne_zero x).hasFDerivAt
    have hm := congrArg (fun L : E3 →L[ℝ] ℝ => L e) (hdu.mul hdv).fderiv
    change (fderiv ℝ (fun z => u z * v z) x) e = u x * fderiv ℝ v x e + v x * fderiv ℝ u x e at hm
    linarith
  have h0' : ∫ x : E3, (fderiv ℝ u x e * v x + u x * fderiv ℝ v x e) = 0 := by
    have heq : (fun x : E3 => fderiv ℝ u x e * v x + u x * fderiv ℝ v x e) =
        fun x => fderiv ℝ (fun z => u z * v z) x e := by
      ext x; exact (hprod x).symm
    rw [heq]; exact h0
  have hint1 : Integrable (fun x : E3 => fderiv ℝ u x e * v x) volume :=
    (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hv.continuous).integrable_of_hasCompactSupport
      hvs.mul_left
  have hint2 : Integrable (fun x : E3 => u x * fderiv ℝ v x e) volume :=
    (hu.continuous.mul ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      hus.mul_right
  rw [integral_add hint1 hint2] at h0'
  linarith

/-- Green's identity on `ℝ³` for `C²` compactly supported functions: `∫ Δf · g = ∫ f · Δg`. -/
private lemma integral_laplacian_mul_eq_integral_mul_laplacian {f g : E3 → ℝ}
    (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    (hg : ContDiff ℝ 2 g) (hgs : HasCompactSupport g) :
    ∫ x : E3, Δ f x * g x = ∫ x : E3, f x * Δ g x := by
  let e : Fin 3 → E3 := fun i => EuclideanSpace.basisFun (Fin 3) ℝ i
  have hlap : ∀ {w : E3 → ℝ}, ContDiff ℝ 2 w → ∀ x : E3,
      Δ w x = ∑ i : Fin 3, fderiv ℝ (fun s => fderiv ℝ w s (e i)) x (e i) := fun hw x =>
    Phi4Critical.Proofs.WeylLemmaBall.laplacian_eq_sum_secondDeriv hw x
  simp_rw [hlap hf, hlap hg, Finset.sum_mul, Finset.mul_sum]
  have hint_l : ∀ i : Fin 3, Integrable (fun x : E3 =>
      fderiv ℝ (fun s => fderiv ℝ f s (e i)) x (e i) * g x) volume := fun i => by
    have hc1 : ContDiff ℝ 1 (fun s => fderiv ℝ f s (e i)) :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact (((hc1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hg.continuous).integrable_of_hasCompactSupport hgs.mul_left
  have hint_r : ∀ i : Fin 3, Integrable (fun x : E3 =>
      f x * fderiv ℝ (fun s => fderiv ℝ g s (e i)) x (e i)) volume := fun i => by
    have hc1 : ContDiff ℝ 1 (fun s => fderiv ℝ g s (e i)) :=
      (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact (hf.continuous.mul ((hc1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      hfs.mul_right
  have hterm : ∀ i : Fin 3,
      ∫ x : E3, fderiv ℝ (fun s => fderiv ℝ f s (e i)) x (e i) * g x =
        ∫ x : E3, f x * fderiv ℝ (fun s => fderiv ℝ g s (e i)) x (e i) := fun i => by
    have hf1 : ContDiff ℝ 1 (fun s => fderiv ℝ f s (e i)) :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hg1 : ContDiff ℝ 1 (fun s => fderiv ℝ g s (e i)) :=
      (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hfs1 : HasCompactSupport (fun s => fderiv ℝ f s (e i)) :=
      (hfs.fderiv ℝ).mono fun s hs => fun h0 => hs (by dsimp only; rw [h0]; simp)
    have hgs1 : HasCompactSupport (fun s => fderiv ℝ g s (e i)) :=
      (hgs.fderiv ℝ).mono fun s hs => fun h0 => hs (by dsimp only; rw [h0]; simp)
    rw [integral_fderiv_mul_eq_neg hf1 hfs1 (hg.of_le (by norm_num)) hgs i,
      integral_fderiv_mul_eq_neg (hf.of_le (by norm_num)) hfs hg1 hgs1 i, neg_neg]
  simp_rw [Fin.sum_univ_three]
  have hl1 := integral_add ((hint_l 0).add (hint_l 1)) (hint_l 2)
  have hl2 := integral_add (hint_l 0) (hint_l 1)
  have hr1 := integral_add ((hint_r 0).add (hint_r 1)) (hint_r 2)
  have hr2 := integral_add (hint_r 0) (hint_r 1)
  dsimp only [Pi.add_apply] at hl1 hl2 hr1 hr2
  rw [hl1, hl2, hr1, hr2, hterm 0, hterm 1, hterm 2]

/-- Lift `Δ q` to a `RealTest` for any smooth compactly supported `q : E3 → ℝ`. -/
private lemma contDiff_laplacian {q : E3 → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (Δ q) := by
  have hEq : Δ q = fun x => ∑ i : Fin 3,
      fderiv ℝ (fun s => fderiv ℝ q s (EuclideanSpace.basisFun (Fin 3) ℝ i)) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    ext x
    exact Phi4Critical.Proofs.WeylLemmaBall.laplacian_eq_sum_secondDeriv (hq.of_le (by simp)) x
  rw [hEq]
  refine ContDiff.sum fun i _ => ?_
  have h1 : ContDiff ℝ ∞ (fun s => fderiv ℝ q s (EuclideanSpace.basisFun (Fin 3) ℝ i)) :=
    (hq.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  exact (h1.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

private lemma tsupport_laplacian_subset (q : E3 → ℝ) :
    tsupport (Δ q) ⊆ tsupport q := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport q)
  by_contra hnot
  have hzero : q =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport q).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hlap0 : Δ q x = 0 := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis q (EuclideanSpace.basisFun (Fin 3) ℝ)]
    have hifd : iteratedFDeriv ℝ 2 q x = 0 := by
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hzero 2).self_of_nhds]; simp
    simp [hifd]
  exact hx hlap0

private def laplacianTest {q : E3 → ℝ} (hq : ContDiff ℝ ∞ q) (hqs : HasCompactSupport q) :
    RealTest :=
  ofSmoothCompact (contDiff_laplacian hq)
    (HasCompactSupport.of_support_subset_isCompact hqs.isCompact
      ((subset_tsupport _).trans (tsupport_laplacian_subset q)))

private lemma laplacianTest_apply {q : E3 → ℝ} (hq : ContDiff ℝ ∞ q) (hqs : HasCompactSupport q)
    (x : E3) : laplacianTest hq hqs x = Δ q x :=
  rfl

private lemma laplacianTest_tsupport_subset {q : E3 → ℝ} (hq : ContDiff ℝ ∞ q)
    (hqs : HasCompactSupport q) :
    tsupport (laplacianTest hq hqs : E3 → ℝ) ⊆ tsupport q :=
  tsupport_laplacian_subset q

/-- Translation invariance of the Laplacian on `ℝ³`. -/
private lemma laplacian_comp_sub_right (f : E3 → ℝ) (y x : E3) :
    Δ (fun z : E3 => f (z - y)) x = Δ f (x - y) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomp : (fun z : E3 => f (z - y)) = fun z : E3 => f (z + (-y)) := by
    ext z; simp [sub_eq_add_neg]
  rw [hcomp, iteratedFDeriv_comp_add_right, sub_eq_add_neg]

/-- `∬ Δq(x) h(y) ‖x - y‖⁻¹ dx dy = 0` when `tsupport q` and `tsupport h` are disjoint. -/
private lemma integral_laplacian_mul_inv_norm_eq_zero {q : E3 → ℝ}
    (hq : ContDiff ℝ ∞ q) (hqs : HasCompactSupport q)
    {h : RealTest} (hhs : HasCompactSupport (h : E3 → ℝ))
    (hdisj : ∀ x ∈ tsupport q, ∀ y ∈ tsupport (h : E3 → ℝ), x ≠ y) :
    ∫ x : E3, ∫ y : E3, Δ q x * h y * ‖x - y‖⁻¹ = 0 := by
  by_cases hne : (tsupport q ×ˢ tsupport (h : E3 → ℝ)).Nonempty
  · have hcomp : IsCompact (tsupport q ×ˢ tsupport (h : E3 → ℝ)) :=
      hqs.isCompact.prod hhs.isCompact
    have hcont_dist : ContinuousOn (fun p : E3 × E3 => ‖p.1 - p.2‖)
        (tsupport q ×ˢ tsupport (h : E3 → ℝ)) :=
      ((continuous_fst.sub continuous_snd).norm).continuousOn
    obtain ⟨p₀, hp₀, hmin⟩ := hcomp.exists_isMinOn hne hcont_dist
    let δ : ℝ := ‖p₀.1 - p₀.2‖
    have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj p₀.1 hp₀.1 p₀.2 hp₀.2))
    have hsep : ∀ x ∈ tsupport q, ∀ y ∈ tsupport (h : E3 → ℝ), δ ≤ ‖x - y‖ :=
      fun x hx y hy => isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩
    have hprod_int : Integrable (fun p : E3 × E3 => Δ q p.1 * h p.2 * ‖p.1 - p.2‖⁻¹)
        (volume.prod volume) := by
      have hm1 : Measurable (fun p : E3 × E3 => Δ q p.1) :=
        (contDiff_laplacian hq).continuous.measurable.comp measurable_fst
      have hm2 : Measurable (fun p : E3 × E3 => h p.2) :=
        h.continuous.measurable.comp measurable_snd
      have hm3 : Measurable (fun p : E3 × E3 => ‖p.1 - p.2‖⁻¹) :=
        (measurable_fst.sub measurable_snd).norm.inv
      have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => Δ q p.1 * h p.2 * ‖p.1 - p.2‖⁻¹)
          (volume.prod volume) := ((hm1.mul hm2).mul hm3).aestronglyMeasurable
      have hlap_int : Integrable (Δ q) volume :=
        (contDiff_laplacian hq).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hqs.isCompact
            ((subset_tsupport _).trans (tsupport_laplacian_subset q)))
      refine ((hlap_int.abs.mul_prod h.integrable.abs).const_mul δ⁻¹).mono' hmeas
        (Eventually.of_forall fun p => ?_)
      change ‖Δ q p.1 * h p.2 * ‖p.1 - p.2‖⁻¹‖ ≤ δ⁻¹ * (|Δ q p.1| * |h p.2|)
      by_cases hp1 : p.1 ∈ tsupport q
      · by_cases hp2 : p.2 ∈ tsupport (h : E3 → ℝ)
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_norm]
          have hinv : ‖p.1 - p.2‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (hsep p.1 hp1 p.2 hp2)
          have hmul := mul_le_mul_of_nonneg_left hinv
            (mul_nonneg (abs_nonneg (Δ q p.1)) (abs_nonneg (h p.2)))
          linarith
        · simp [image_eq_zero_of_notMem_tsupport hp2]
      · have h0 : Δ q p.1 = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
          hp1 (tsupport_laplacian_subset q hm)
        simp [h0]
    rw [integral_integral_swap hprod_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ∈ tsupport (h : E3 → ℝ)
    · have hpull : (∫ x : E3, Δ q x * h y * ‖x - y‖⁻¹) = h y * ∫ x : E3, Δ q x * ‖x - y‖⁻¹ := by
        rw [← integral_const_mul]; congr 1; ext x; ring
      rw [hpull]
      suffices hzero : ∫ x : E3, Δ q x * ‖x - y‖⁻¹ = 0 by rw [hzero, mul_zero]; rfl
      obtain ⟨R, hR⟩ := hqs.isCompact.isBounded.subset_closedBall (0 : E3)
      let R₁ : ℝ := max R 0 + 1
      have hR₁_pos : 0 < R₁ := by dsimp [R₁]; linarith [le_max_right R 0]
      let b_big : ContDiffBump (0 : E3) :=
        { rIn := R₁
          rOut := R₁ + 1
          rIn_pos := hR₁_pos
          rIn_lt_rOut := by linarith }
      let b_y : ContDiffBump y :=
        { rIn := δ / 4
          rOut := δ / 2
          rIn_pos := by positivity
          rIn_lt_rOut := by linarith }
      let g : E3 → ℝ := fun x => b_big x * (1 - b_y x) * ‖x - y‖⁻¹
      have hg_supp : HasCompactSupport g := by
        refine b_big.hasCompactSupport.mono fun x hx h0 => hx ?_
        simp [g, h0]
      have hg_diff : ContDiff ℝ 2 g := by
        rw [contDiff_iff_contDiffAt]
        intro x
        by_cases hxy : ‖x - y‖ < δ / 4
        · have hzero_nhd : g =ᶠ[𝓝 x] 0 := by
            have hopen : IsOpen (Metric.ball y (δ / 4)) := Metric.isOpen_ball
            have hxmem : x ∈ Metric.ball y (δ / 4) := by rwa [Metric.mem_ball, dist_eq_norm]
            filter_upwards [hopen.mem_nhds hxmem] with z hz
            have hby1 : b_y z = 1 :=
              b_y.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
            simp [g, hby1]
          exact contDiffAt_const.congr_of_eventuallyEq hzero_nhd
        · have hne_xy : x - y ≠ 0 := by
            intro h0; rw [h0, norm_zero] at hxy; linarith
          have hinv : ContDiffAt ℝ 2 (fun z : E3 => ‖z - y‖⁻¹) x := by
            have h1 : ContDiffAt ℝ 2 (fun w : E3 => ‖w‖⁻¹) (x - y) :=
              (contDiffAt_inv_norm hne_xy).of_le (by simp)
            have hsub_cd : ContDiffAt ℝ 2 (fun z : E3 => z - y) x :=
              contDiffAt_id.sub contDiffAt_const
            change ContDiffAt ℝ 2 ((fun w : E3 => ‖w‖⁻¹) ∘ (fun z : E3 => z - y)) x
            exact h1.comp x hsub_cd
          exact ((b_big.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).mul
            (contDiffAt_const.sub (b_y.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)))).mul hinv
      have hg_eq_near : ∀ x ∈ tsupport q, g =ᶠ[𝓝 x] fun z : E3 => ‖z - y‖⁻¹ := by
        intro x hx
        have hxR : ‖x‖ < R₁ := by
          have h1 := Metric.mem_closedBall.mp (hR hx)
          rw [dist_zero_right] at h1
          dsimp [R₁]; linarith [le_max_left R 0]
        have hxδ : δ / 2 < ‖x - y‖ := by linarith [hsep x hx y hy]
        have hopen1 : IsOpen (Metric.ball (0 : E3) R₁) := Metric.isOpen_ball
        have hopen2 : IsOpen (Metric.closedBall y (δ / 2))ᶜ := Metric.isClosed_closedBall.isOpen_compl
        filter_upwards [hopen1.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right]),
          hopen2.mem_nhds (by rw [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]; exact hxδ)]
          with z hz1 hz2
        have hb1 : b_big z = 1 := b_big.one_of_mem_closedBall (Metric.ball_subset_closedBall hz1)
        have hb2 : b_y z = 0 := b_y.zero_of_le_dist (by
          rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hz2; exact hz2.le)
        simp [g, hb1, hb2]
      have hlhs : (∫ x : E3, Δ q x * ‖x - y‖⁻¹) = ∫ x : E3, Δ q x * g x := by
        congr 1; ext x
        by_cases hx : x ∈ tsupport q
        · rw [(hg_eq_near x hx).self_of_nhds]
        · have h0 : Δ q x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
            hx (tsupport_laplacian_subset q hm)
          simp [h0]
      rw [hlhs, integral_laplacian_mul_eq_integral_mul_laplacian (hq.of_le (by simp)) hqs hg_diff hg_supp]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport q
      · have hlap_g : Δ g x = 0 := by
          rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin 3) ℝ)]
          dsimp only
          have heq_ifd : iteratedFDeriv ℝ 2 g x = iteratedFDeriv ℝ 2 (fun z : E3 => ‖z - y‖⁻¹) x :=
            (Filter.EventuallyEq.iteratedFDeriv ℝ (hg_eq_near x hx) 2).self_of_nhds
          rw [heq_ifd]
          have hlap2 : Δ (fun z : E3 => ‖z - y‖⁻¹) x = 0 := by
            rw [laplacian_comp_sub_right (fun w : E3 => ‖w‖⁻¹) y x,
              laplacian_inv_norm_eq_zero (sub_ne_zero.mpr (hdisj x hx y hy))]
          rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (fun z : E3 => ‖z - y‖⁻¹)
            (EuclideanSpace.basisFun (Fin 3) ℝ)] at hlap2
          exact hlap2
        dsimp only; rw [hlap_g, mul_zero]; rfl
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · rw [Set.not_nonempty_iff_eq_empty, Set.prod_eq_empty_iff] at hne
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    rcases hne with hq0 | hh0
    · have h0 : Δ q x = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
        have := tsupport_laplacian_subset q hm; rw [hq0] at this; exact this
      simp [h0]
    · have h0 : h y = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
        rw [hh0] at hm; exact hm
      simp [h0]

/-! ### 4. Hilbert-space Riesz density `u` on `ball 0 (1/3)` and pointwise a.e. bounds -/

/-- If `∫_U f · q ≥ 0` for all nonnegative compactly supported tests in an open `U ⊆ E3`,
then `f ≥ 0` a.e. on `U`. -/
private lemma ae_nonneg_of_forall_integral_nonneg_on_open
    {U : Set E3} (hU : IsOpen U) {f : E3 → ℝ} (hf : IntegrableOn f U volume)
    (hnn : ∀ q : RealTest, (∀ x, 0 ≤ q x) → tsupport (q : E3 → ℝ) ⊆ U →
      0 ≤ ∫ x in U, f x * q x) :
    ∀ᵐ x ∂(volume.restrict U), 0 ≤ f x := by
  let f_ext : E3 → ℝ := U.indicator f
  have hf_int : Integrable f_ext volume :=
    (integrable_indicator_iff hU.measurableSet).mpr hf
  have hfl : LocallyIntegrable f_ext volume := hf_int.locallyIntegrable
  let φ : ℕ → ContDiffBump (0 : E3) := fun n =>
    { rIn := 1 / (2 * ((n : ℝ) + 2))
      rOut := 1 / ((n : ℝ) + 2)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hpos]; nlinarith }
  have hφlim : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [φ] using h1.const_div_atTop 1
  have hφratio : ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn := Eventually.of_forall fun n => by
    dsimp [φ]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hpos (by positivity)]; nlinarith
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφlim hφratio hfl
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [hlim] with x hx hxU
  rw [show f x = f_ext x from (Set.indicator_of_mem hxU f).symm]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  refine ge_of_tendsto hx ?_
  filter_upwards [hφlim.eventually (gt_mem_nhds hr)] with n hn
  let g_n : E3 → ℝ := fun y => (φ n).normed volume (x - y)
  have hg_diff : ContDiff ℝ ∞ g_n :=
    (φ n).contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hg_supp_sub : tsupport g_n ⊆ Metric.closedBall x (φ n).rOut := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    have hmem : x - y ∈ tsupport ((φ n).normed volume) := subset_tsupport _ hy
    rw [(φ n).tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right] at hmem
    rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  have hg_supp : HasCompactSupport g_n :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (φ n).rOut)
      ((subset_tsupport _).trans hg_supp_sub)
  let q_n : RealTest := ofSmoothCompact hg_diff hg_supp
  have hq_nn : ∀ y, 0 ≤ q_n y := fun y => (φ n).nonneg_normed (x - y)
  have hq_sub : tsupport (q_n : E3 → ℝ) ⊆ U :=
    hg_supp_sub.trans ((Metric.closedBall_subset_ball hn).trans hball)
  have hconv_eq : ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f_ext) x =
      ∫ y in U, f y * q_n y := by
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hsub : (∫ t : E3, (φ n).normed volume t * f_ext (x - t)) =
        ∫ y : E3, (φ n).normed volume (x - y) * f_ext y := by
      have h1 := integral_sub_left_eq_self (fun y : E3 => (φ n).normed volume (x - y) * f_ext y) volume x
      simpa only [sub_sub_cancel] using h1
    rw [hsub, ← integral_indicator hU.measurableSet]
    congr 1; ext y
    dsimp only [f_ext]
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, ofSmoothCompact_apply]; dsimp only [g_n]; ring
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  rw [hconv_eq]
  exact hnn q_n hq_nn hq_sub

/-- Hilbert-space Riesz representation on `ball 0 (1/3)` for a positive bounded linear functional `Λ`. -/
private lemma exists_density_on_ball
    (Λ : RealTest → ℝ)
    (hΛ_add : ∀ q₁ q₂ : RealTest, HasCompactSupport (q₁ : E3 → ℝ) → HasCompactSupport (q₂ : E3 → ℝ) →
      Λ (q₁ + q₂) = Λ q₁ + Λ q₂)
    (hΛ_smul : ∀ (c : ℝ) (q : RealTest), HasCompactSupport (q : E3 → ℝ) →
      Λ (c • q) = c * Λ q)
    {M M' : ℝ} (hM : 0 < M) (_hM' : 0 < M')
    (hΛ_nonneg : ∀ q : RealTest, (∀ x, 0 ≤ q x) →
      tsupport (q : E3 → ℝ) ⊆ Metric.ball (0 : E3) (1 / 3) → 0 ≤ Λ q)
    (hΛ_upper : ∀ q : RealTest, (∀ x, 0 ≤ q x) →
      tsupport (q : E3 → ℝ) ⊆ Metric.ball (0 : E3) (1 / 3) → Λ q ≤ M * ∫ x : E3, q x)
    (hΛ_annulus : ∀ q : RealTest, (∀ x, 0 ≤ q x) →
      tsupport (q : E3 → ℝ) ⊆ {x : E3 | 1 / 5 < ‖x‖ ∧ ‖x‖ < 1 / 3} → Λ q ≤ M' * ∫ x : E3, q x) :
    ∃ u : E3 → ℝ,
      IntegrableOn u (Metric.ball (0 : E3) (1 / 3)) volume ∧
      (∀ q : RealTest, tsupport (q : E3 → ℝ) ⊆ Metric.ball (0 : E3) (1 / 3) →
        Λ q = ∫ x in Metric.ball (0 : E3) (1 / 3), u x * q x) ∧
      (∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) (1 / 3))), 0 ≤ u x ∧ u x ≤ M) ∧
      (∀ᵐ x ∂(volume.restrict {x : E3 | 1 / 5 < ‖x‖ ∧ ‖x‖ < 1 / 3}), u x ≤ M') := by
  let B : Set E3 := Metric.ball (0 : E3) (1 / 3)
  let μB : Measure E3 := volume.restrict B
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B < ⊤ := measure_ball_lt_top (x := (0 : E3)) (r := (1 / 3 : ℝ))
  have : IsFiniteMeasure μB := ⟨by simp [μB, hB_fin]⟩
  have hcs_of_sub : ∀ {q : RealTest}, tsupport (q : E3 → ℝ) ⊆ B → HasCompactSupport (q : E3 → ℝ) :=
    fun hq => HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (1 / 3))
      ((subset_tsupport _).trans (hq.trans Metric.ball_subset_closedBall))
  have hΛ_zero : Λ 0 = 0 := by
    have h := hΛ_smul 0 0 (HasCompactSupport.zero (α := E3) (β := ℝ))
    simpa using h
  -- Step 1: L¹ bound |Λ q| ≤ M * ∫ x in B, |q x| for every (signed!) q supported in B
  have hL1_bound : ∀ q : RealTest, tsupport (q : E3 → ℝ) ⊆ B →
      |Λ q| ≤ M * ∫ x in B, |q x| := by
    intro q hq
    by_cases hne : (tsupport (q : E3 → ℝ)).Nonempty
    · have hcomp : IsCompact (tsupport (q : E3 → ℝ)) := (hcs_of_sub hq).isCompact
      obtain ⟨x₀, hx₀, hmax⟩ := hcomp.exists_isMaxOn hne continuous_norm.continuousOn
      have hx₀_lt : ‖x₀‖ < 1 / 3 := by simpa [B, Metric.mem_ball, dist_zero_right] using hq hx₀
      let r₁ : ℝ := max (‖x₀‖ + (1 / 3 - ‖x₀‖) / 3) (1 / 6)
      have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have hr₁_lt : r₁ < 1 / 3 := max_lt (by linarith) (by norm_num)
      have hx₀_le : ‖x₀‖ ≤ r₁ := le_trans (by linarith) (le_max_left _ _)
      let r₂ : ℝ := (r₁ + 1 / 3) / 2
      have hr₁₂ : r₁ < r₂ := by dsimp [r₂]; linarith
      have hr₂_lt : r₂ < 1 / 3 := by dsimp [r₂]; linarith
      let χ : ContDiffBump (0 : E3) :=
        { rIn := r₁
          rOut := r₂
          rIn_pos := hr₁_pos
          rIn_lt_rOut := hr₁₂ }
      have hχ_one : ∀ x ∈ tsupport (q : E3 → ℝ), χ x = 1 := fun x hx =>
        χ.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hmax hx).trans hx₀_le)
      have hχ_sub : tsupport (χ : E3 → ℝ) ⊆ B :=
        (χ.tsupport_eq.le).trans (Metric.closedBall_subset_ball hr₂_lt)
      have hbound_eps : ∀ ε : ℝ, 0 < ε →
          |Λ q| ≤ M * ((∫ x in B, |q x|) + ε * volume.real B) := by
        intro ε hε
        let g : E3 → ℝ := fun x => χ x * Real.sqrt ((q x) ^ 2 + ε ^ 2)
        have hg_diff : ContDiff ℝ ∞ g := by
          refine χ.contDiff.mul ?_
          rw [contDiff_iff_contDiffAt]
          intro x
          have hpos : 0 < (q x) ^ 2 + ε ^ 2 := by positivity
          have hsq : ContDiffAt ℝ ∞ Real.sqrt ((q x) ^ 2 + ε ^ 2) := by
            rw [contDiffAt_infty]
            intro n
            have hEq : Real.sqrt = fun t : ℝ => t ^ ((1 / 2 : ℝ)) := by
              ext t; exact Real.sqrt_eq_rpow t
            rw [hEq]
            exact Real.contDiffAt_rpow_const (Or.inl hpos.ne')
          exact hsq.comp x ((((q.smooth (⊤ : ℕ∞)).contDiffAt).pow 2).add contDiffAt_const)
        have hg_supp_sub : tsupport g ⊆ B :=
          (closure_mono fun x hx => by
            rw [Function.mem_support] at hx ⊢
            intro h0; exact hx (by dsimp [g]; rw [h0, zero_mul])).trans hχ_sub
        have hg_supp : HasCompactSupport g :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (1 / 3))
            ((subset_tsupport _).trans (hg_supp_sub.trans Metric.ball_subset_closedBall))
        let G : RealTest := ofSmoothCompact hg_diff hg_supp
        have hG_nn : ∀ x, 0 ≤ G x := fun x =>
          mul_nonneg (χ.nonneg' x) (Real.sqrt_nonneg _)
        have hG_ge_abs : ∀ x, |q x| ≤ G x := fun x => by
          by_cases hx : x ∈ tsupport (q : E3 → ℝ)
          · change |q x| ≤ χ x * Real.sqrt ((q x) ^ 2 + ε ^ 2)
            rw [hχ_one x hx, one_mul, ← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
          · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
            exact hG_nn x
        have hG_plus_nn : ∀ x, 0 ≤ (G + q) x := fun x => by
          change 0 ≤ G x + q x; linarith [(abs_le.mp (hG_ge_abs x)).1]
        have hG_minus_nn : ∀ x, 0 ≤ (G - q) x := fun x => by
          change 0 ≤ G x - q x; linarith [(abs_le.mp (hG_ge_abs x)).2]
        have hsub_plus : tsupport ((G + q : RealTest) : E3 → ℝ) ⊆ B :=
          (tsupport_add (f := (G : E3 → ℝ)) (g := (q : E3 → ℝ))).trans (union_subset hg_supp_sub hq)
        have hsub_minus : tsupport ((G - q : RealTest) : E3 → ℝ) ⊆ B :=
          (tsupport_sub (f := (G : E3 → ℝ)) (g := (q : E3 → ℝ))).trans (union_subset hg_supp_sub hq)
        have h1 : 0 ≤ Λ G + Λ q := by
          rw [← hΛ_add G q hg_supp (hcs_of_sub hq)]
          exact hΛ_nonneg (G + q) hG_plus_nn hsub_plus
        have h2 : 0 ≤ Λ G - Λ q := by
          have hsub_eq : G - q = G + (-1 : ℝ) • q := by ext x; simp [sub_eq_add_neg]
          have h3 := hΛ_nonneg (G - q) hG_minus_nn hsub_minus
          rw [hsub_eq, hΛ_add G ((-1 : ℝ) • q) hg_supp ((hcs_of_sub hq).smul_left),
            hΛ_smul (-1) q (hcs_of_sub hq)] at h3
          linarith
        have habs : |Λ q| ≤ Λ G := abs_le.mpr ⟨by linarith, by linarith⟩
        have hup : Λ G ≤ M * ∫ x : E3, G x := hΛ_upper G hG_nn hg_supp_sub
        have hint_B : (∫ x : E3, G x) = ∫ x in B, G x := by
          rw [← integral_indicator hB_meas]
          congr 1; ext x
          by_cases hx : x ∈ B
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx]
            exact image_eq_zero_of_notMem_tsupport fun hm => hx (hg_supp_sub hm)
        have hG_le : ∀ x : E3, G x ≤ |q x| + ε := fun x => by
          change χ x * Real.sqrt ((q x) ^ 2 + ε ^ 2) ≤ |q x| + ε
          have hsqrt : Real.sqrt ((q x) ^ 2 + ε ^ 2) ≤ |q x| + ε := by
            rw [Real.sqrt_le_left (by positivity)]
            have : |q x| ^ 2 = (q x) ^ 2 := sq_abs (q x)
            nlinarith [abs_nonneg (q x)]
          exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) χ.le_one).trans hsqrt
        have hint_le : ∫ x in B, G x ≤ (∫ x in B, |q x|) + ε * volume.real B := by
          calc ∫ x in B, G x
              ≤ ∫ x in B, (|q x| + ε) :=
                integral_mono G.integrable.integrableOn
                  (q.integrable.abs.integrableOn.add (integrableOn_const hB_fin.ne)) hG_le
            _ = (∫ x in B, |q x|) + ε * volume.real B := by
                rw [integral_add q.integrable.abs.integrableOn (integrableOn_const hB_fin.ne),
                  setIntegral_const, smul_eq_mul, mul_comm]
        calc |Λ q| ≤ Λ G := habs
          _ ≤ M * ∫ x : E3, G x := hup
          _ = M * ∫ x in B, G x := by rw [hint_B]
          _ ≤ M * ((∫ x in B, |q x|) + ε * volume.real B) :=
              mul_le_mul_of_nonneg_left hint_le hM.le
      have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      have ht : Tendsto (fun ε : ℝ => M * ((∫ x in B, |q x|) + ε * volume.real B))
          (𝓝[>] 0) (𝓝 (M * ((∫ x in B, |q x|) + 0 * volume.real B))) :=
        ((tendsto_const_nhds.add (hid.mul_const _)).const_mul M)
      simpa only [zero_mul, add_zero] using ge_of_tendsto ht
        (eventually_of_mem self_mem_nhdsWithin hbound_eps)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hq0 : q = 0 := by
        ext x; exact image_eq_zero_of_notMem_tsupport (by rw [hne]; exact Set.notMem_empty x)
      rw [hq0, hΛ_zero, abs_zero]
      exact mul_nonneg hM.le (setIntegral_nonneg hB_meas fun _ _ => abs_nonneg _)
  -- Step 2: Bounded linear functional on the subspace V ⊆ Lp ℝ 2 μB of smooth compact tests in B
  have hmemLp2 : ∀ q : RealTest, MemLp (q : E3 → ℝ) 2 μB := fun q =>
    MemLp.of_bound q.continuous.aestronglyMeasurable ‖q.toBoundedContinuousFunction‖
      (Eventually.of_forall fun x => q.toBoundedContinuousFunction.norm_coe_le_norm x)
  let V : Submodule ℝ (Lp ℝ 2 μB) :=
    { carrier := {f : Lp ℝ 2 μB | ∃ q : RealTest, tsupport (q : E3 → ℝ) ⊆ B ∧ (hmemLp2 q).toLp q = f}
      zero_mem' := ⟨0, by simp, by
        apply Lp.ext; exact (hmemLp2 0).coeFn_toLp.trans (Lp.coeFn_zero ℝ 2 μB).symm⟩
      add_mem' := by
        rintro f₁ f₂ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩
        refine ⟨q₁ + q₂, (tsupport_add (f := (q₁ : E3 → ℝ)) (g := (q₂ : E3 → ℝ))).trans
          (union_subset hq₁ hq₂), ?_⟩
        apply Lp.ext
        filter_upwards [(hmemLp2 (q₁ + q₂)).coeFn_toLp,
          Lp.coeFn_add ((hmemLp2 q₁).toLp q₁) ((hmemLp2 q₂).toLp q₂),
          (hmemLp2 q₁).coeFn_toLp, (hmemLp2 q₂).coeFn_toLp] with x hx hadd h1 h2
        rw [hx, hadd]; dsimp only [Pi.add_apply]; rw [h1, h2]; rfl
      smul_mem' := by
        rintro c f ⟨q, hq, rfl⟩
        refine ⟨c • q, (tsupport_smul_subset_right (fun _ => c) (q : E3 → ℝ)).trans hq, ?_⟩
        apply Lp.ext
        filter_upwards [(hmemLp2 (c • q)).coeFn_toLp,
          Lp.coeFn_smul c ((hmemLp2 q).toLp q), (hmemLp2 q).coeFn_toLp] with x hx hsm h1
        rw [hx, hsm]; dsimp only [Pi.smul_apply]; rw [h1]; rfl }
  -- L² bound on V: for any q supported in B, |Λ q| ≤ (M * √(volume.real B)) * ‖toLp q‖
  let K : ℝ := M * Real.sqrt (volume.real B)
  have hK0 : 0 ≤ K := by positivity
  have hL2_bound : ∀ q : RealTest, tsupport (q : E3 → ℝ) ⊆ B →
      |Λ q| ≤ K * ‖(hmemLp2 q).toLp q‖ := by
    intro q hq
    have hcs : ∫ x in B, |q x| ≤ Real.sqrt (volume.real B) * ‖(hmemLp2 q).toLp q‖ := by
      let one_Lp : Lp ℝ 2 μB := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
      let abs_Lp : Lp ℝ 2 μB := (hmemLp2 q).abs.toLp |⇑q|
      have hinner : ∫ x in B, |q x| = inner ℝ one_Lp abs_Lp := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, (hmemLp2 q).abs.coeFn_toLp] with x h1 h2
        dsimp only [one_Lp, abs_Lp]
        rw [h1, h2]; simp
      rw [hinner]
      have hcs1 := real_inner_le_norm one_Lp abs_Lp
      have hnorm1 : ‖one_Lp‖ = Real.sqrt (volume.real B) := by
        rw [norm_eq_sqrt_real_inner, L2.inner_def]
        have h1 : ∫ x, inner ℝ ((one_Lp : E3 → ℝ) x) ((one_Lp : E3 → ℝ) x) ∂μB = volume.real B := by
          have hae : (fun x => inner ℝ ((one_Lp : E3 → ℝ) x) ((one_Lp : E3 → ℝ) x)) =ᵐ[μB]
              fun _ => (1 : ℝ) := by
            filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with x hx
            dsimp only [one_Lp]; rw [hx]; simp
          rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one]
          simp [μB, Measure.real]
        rw [h1]
      have hnorm2 : ‖abs_Lp‖ = ‖(hmemLp2 q).toLp q‖ := by
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, L2.inner_def, L2.inner_def]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [(hmemLp2 q).abs.coeFn_toLp, (hmemLp2 q).coeFn_toLp] with x h1 h2
        dsimp only [abs_Lp]
        rw [h1, h2]
        simp
      rwa [hnorm1, hnorm2] at hcs1
    calc |Λ q| ≤ M * ∫ x in B, |q x| := hL1_bound q hq
      _ ≤ M * (Real.sqrt (volume.real B) * ‖(hmemLp2 q).toLp q‖) :=
          mul_le_mul_of_nonneg_left hcs hM.le
      _ = K * ‖(hmemLp2 q).toLp q‖ := by dsimp [K]; ring
  have hwell : ∀ {q₁ q₂ : RealTest}, tsupport (q₁ : E3 → ℝ) ⊆ B → tsupport (q₂ : E3 → ℝ) ⊆ B →
      (hmemLp2 q₁).toLp q₁ = (hmemLp2 q₂).toLp q₂ → Λ q₁ = Λ q₂ := by
    intro q₁ q₂ hq₁ hq₂ hEq
    have hdiff_zero : (hmemLp2 (q₁ - q₂)).toLp (q₁ - q₂) = 0 := by
      apply Lp.ext
      have hEq_ae : (q₁ : E3 → ℝ) =ᵐ[μB] (q₂ : E3 → ℝ) := by
        have h1 := (hmemLp2 q₁).coeFn_toLp
        have h2 := (hmemLp2 q₂).coeFn_toLp
        rw [hEq] at h1
        exact h1.symm.trans h2
      filter_upwards [(hmemLp2 (q₁ - q₂)).coeFn_toLp, Lp.coeFn_zero ℝ 2 μB, hEq_ae] with x hx h0 h12
      rw [hx, h0]; change q₁ x - q₂ x = 0; linarith
    have hsub_supp : tsupport ((q₁ - q₂ : RealTest) : E3 → ℝ) ⊆ B :=
      (tsupport_sub (f := (q₁ : E3 → ℝ)) (g := (q₂ : E3 → ℝ))).trans (union_subset hq₁ hq₂)
    have h0 := hL2_bound (q₁ - q₂) hsub_supp
    rw [hdiff_zero, norm_zero, mul_zero] at h0
    have hΛ0 : Λ (q₁ - q₂) = 0 := abs_nonpos_iff.mp h0
    have hsub_eq : q₁ - q₂ = q₁ + (-1 : ℝ) • q₂ := by ext x; simp [sub_eq_add_neg]
    rw [hsub_eq, hΛ_add q₁ ((-1 : ℝ) • q₂) (hcs_of_sub hq₁) ((hcs_of_sub hq₂).smul_left),
      hΛ_smul (-1) q₂ (hcs_of_sub hq₂)] at hΛ0
    linarith
  let L₀_fun : V → ℝ := fun f => Λ (Classical.choose f.2)
  have hL₀_eq : ∀ (q : RealTest) (hq : tsupport (q : E3 → ℝ) ⊆ B),
      L₀_fun ⟨(hmemLp2 q).toLp q, ⟨q, hq, rfl⟩⟩ = Λ q := fun q hq => by
    dsimp [L₀_fun]
    have hspec := Classical.choose_spec (⟨q, hq, rfl⟩ : ∃ q' : RealTest,
      tsupport (q' : E3 → ℝ) ⊆ B ∧ (hmemLp2 q').toLp q' = (hmemLp2 q).toLp q)
    exact hwell hspec.1 hq hspec.2
  let L₀_lin : V →ₗ[ℝ] ℝ :=
    { toFun := L₀_fun
      map_add' := by
        rintro ⟨_, q₁, hq₁, rfl⟩ ⟨_, q₂, hq₂, rfl⟩
        have hsum_supp : tsupport ((q₁ + q₂ : RealTest) : E3 → ℝ) ⊆ B :=
          (tsupport_add (f := (q₁ : E3 → ℝ)) (g := (q₂ : E3 → ℝ))).trans (union_subset hq₁ hq₂)
        have hsum_eq : (hmemLp2 q₁).toLp q₁ + (hmemLp2 q₂).toLp q₂ = (hmemLp2 (q₁ + q₂)).toLp (q₁ + q₂) := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_add ((hmemLp2 q₁).toLp q₁) ((hmemLp2 q₂).toLp q₂),
            (hmemLp2 q₁).coeFn_toLp, (hmemLp2 q₂).coeFn_toLp, (hmemLp2 (q₁ + q₂)).coeFn_toLp]
            with x hadd h1 h2 h12
          rw [hadd, h12]; dsimp only [Pi.add_apply]; rw [h1, h2]; rfl
        have hmem_eq : (⟨(hmemLp2 q₁).toLp q₁, ⟨q₁, hq₁, rfl⟩⟩ : V) +
            ⟨(hmemLp2 q₂).toLp q₂, ⟨q₂, hq₂, rfl⟩⟩ =
            ⟨(hmemLp2 (q₁ + q₂)).toLp (q₁ + q₂), ⟨q₁ + q₂, hsum_supp, rfl⟩⟩ :=
          Subtype.ext hsum_eq
        rw [hmem_eq, hL₀_eq (q₁ + q₂) hsum_supp, hL₀_eq q₁ hq₁, hL₀_eq q₂ hq₂,
          hΛ_add q₁ q₂ (hcs_of_sub hq₁) (hcs_of_sub hq₂)]
      map_smul' := by
        rintro c ⟨_, q, hq, rfl⟩
        have hsm_supp : tsupport ((c • q : RealTest) : E3 → ℝ) ⊆ B :=
          (tsupport_smul_subset_right (fun _ => c) (q : E3 → ℝ)).trans hq
        have hsm_eq : c • (hmemLp2 q).toLp q = (hmemLp2 (c • q)).toLp (c • q) := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_smul c ((hmemLp2 q).toLp q),
            (hmemLp2 q).coeFn_toLp, (hmemLp2 (c • q)).coeFn_toLp] with x hsm h1 h2
          rw [hsm, h2]; dsimp only [Pi.smul_apply]; rw [h1]; rfl
        have hmem_eq : c • (⟨(hmemLp2 q).toLp q, ⟨q, hq, rfl⟩⟩ : V) =
            ⟨(hmemLp2 (c • q)).toLp (c • q), ⟨c • q, hsm_supp, rfl⟩⟩ :=
          Subtype.ext hsm_eq
        rw [hmem_eq, hL₀_eq (c • q) hsm_supp, RingHom.id_apply, smul_eq_mul, hL₀_eq q hq,
          hΛ_smul c q (hcs_of_sub hq)] }
  let L₀ : StrongDual ℝ V := L₀_lin.mkContinuous K fun f => by
    rcases f with ⟨_, q, hq, rfl⟩
    change |L₀_fun ⟨(hmemLp2 q).toLp q, ⟨q, hq, rfl⟩⟩| ≤ K * ‖(hmemLp2 q).toLp q‖
    rw [hL₀_eq q hq]
    exact hL2_bound q hq
  -- Step 3: Hahn-Banach extension to Lp ℝ 2 μB + Hilbert-space Riesz representation
  obtain ⟨L, hL_ext, _⟩ := exists_extension_norm_eq V L₀
  let u_Lp : Lp ℝ 2 μB := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μB)).symm L
  let u : E3 → ℝ := (u_Lp : E3 → ℝ)
  have hu_int : IntegrableOn u B volume :=
    (Lp.memLp u_Lp).integrable one_le_two
  have hu_rep : ∀ q : RealTest, tsupport (q : E3 → ℝ) ⊆ B →
      Λ q = ∫ x in B, u x * q x := by
    intro q hq
    have h1 : Λ q = L ((hmemLp2 q).toLp q) := by
      have := hL_ext ⟨(hmemLp2 q).toLp q, ⟨q, hq, rfl⟩⟩
      simpa [L₀, L₀_lin, hL₀_eq q hq] using this.symm
    rw [h1]
    have h2 : L ((hmemLp2 q).toLp q) = inner ℝ u_Lp ((hmemLp2 q).toLp q) := by
      simp [u_Lp]
    rw [h2, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hmemLp2 q).coeFn_toLp] with x hx
    simp [u, hx, mul_comm]
  -- Step 4: Pointwise a.e. bounds via Lebesgue differentiation
  have hu_nn : ∀ᵐ x ∂μB, 0 ≤ u x :=
    ae_nonneg_of_forall_integral_nonneg_on_open Metric.isOpen_ball hu_int fun q hq_nn hq_sub => by
      rw [← hu_rep q hq_sub]
      exact hΛ_nonneg q hq_nn hq_sub
  have hu_le_M : ∀ᵐ x ∂μB, u x ≤ M := by
    have hnn : ∀ᵐ x ∂μB, 0 ≤ M - u x :=
      ae_nonneg_of_forall_integral_nonneg_on_open Metric.isOpen_ball
        ((integrableOn_const hB_fin.ne).sub hu_int) fun q hq_nn hq_sub => by
          have hint_q : (∫ x : E3, q x) = ∫ x in B, q x := by
            rw [← integral_indicator hB_meas]
            congr 1; ext x
            by_cases hx : x ∈ B
            · rw [Set.indicator_of_mem hx]
            · rw [Set.indicator_of_notMem hx]
              exact image_eq_zero_of_notMem_tsupport fun hm => hx (hq_sub hm)
          have hsub_eq : ∫ x in B, (M - u x) * q x = M * (∫ x in B, q x) - ∫ x in B, u x * q x := by
            have h1 : (fun x : E3 => (M - u x) * q x) = fun x => M * q x - u x * q x := by
              ext x; ring
            have hmq : IntegrableOn (fun x => M * q x) B volume :=
              q.integrable.integrableOn.const_mul M
            have huq : IntegrableOn (fun x => u x * q x) B volume := by
              refine (hu_int.abs.const_mul ‖q.toBoundedContinuousFunction‖).mono'
                (hu_int.aestronglyMeasurable.mul q.continuous.aestronglyMeasurable)
                (Eventually.of_forall fun x => ?_)
              rw [Real.norm_eq_abs, abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (q.toBoundedContinuousFunction.norm_coe_le_norm x) (abs_nonneg _)
            rw [h1, integral_sub hmq huq, integral_const_mul]
          rw [hsub_eq, ← hint_q, ← hu_rep q hq_sub]
          linarith [hΛ_upper q hq_nn hq_sub]
    exact hnn.mono fun x hx => by linarith
  let A : Set E3 := {x : E3 | 1 / 5 < ‖x‖ ∧ ‖x‖ < 1 / 3}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_sub : A ⊆ B := fun x hx => by rw [Metric.mem_ball, dist_zero_right]; exact hx.2
  have hu_le_M' : ∀ᵐ x ∂(volume.restrict A), u x ≤ M' := by
    have hA_fin : volume A < ⊤ := lt_of_le_of_lt (measure_mono hA_sub) hB_fin
    have hnn : ∀ᵐ x ∂(volume.restrict A), 0 ≤ M' - u x :=
      ae_nonneg_of_forall_integral_nonneg_on_open hA_open
        ((integrableOn_const hA_fin.ne).sub (hu_int.mono_set hA_sub)) fun q hq_nn hq_sub => by
          have hint_q : (∫ x : E3, q x) = ∫ x in A, q x := by
            rw [← integral_indicator hA_open.measurableSet]
            congr 1; ext x
            by_cases hx : x ∈ A
            · rw [Set.indicator_of_mem hx]
            · rw [Set.indicator_of_notMem hx]
              exact image_eq_zero_of_notMem_tsupport fun hm => hx (hq_sub hm)
          have huq_eq : ∫ x in B, u x * q x = ∫ x in A, u x * q x := by
            rw [← integral_indicator hB_meas, ← integral_indicator hA_open.measurableSet]
            congr 1; ext x
            by_cases hxA : x ∈ A
            · rw [Set.indicator_of_mem (hA_sub hxA), Set.indicator_of_mem hxA]
            · rw [Set.indicator_of_notMem hxA]
              have hq0 : q x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hxA (hq_sub hm)
              by_cases hxB : x ∈ B <;> simp [hxB, hq0]
          have hsub_eq : ∫ x in A, (M' - u x) * q x = M' * (∫ x in A, q x) - ∫ x in A, u x * q x := by
            have h1 : (fun x : E3 => (M' - u x) * q x) = fun x => M' * q x - u x * q x := by
              ext x; ring
            have hmq : IntegrableOn (fun x => M' * q x) A volume :=
              q.integrable.integrableOn.const_mul M'
            have huq : IntegrableOn (fun x => u x * q x) A volume := by
              refine ((hu_int.mono_set hA_sub).abs.const_mul ‖q.toBoundedContinuousFunction‖).mono'
                ((hu_int.mono_set hA_sub).aestronglyMeasurable.mul q.continuous.aestronglyMeasurable)
                (Eventually.of_forall fun x => ?_)
              rw [Real.norm_eq_abs, abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (q.toBoundedContinuousFunction.norm_coe_le_norm x) (abs_nonneg _)
            rw [h1, integral_sub hmq huq, integral_const_mul]
          rw [hsub_eq, ← hint_q, ← huq_eq, ← hu_rep q (hq_sub.trans hA_sub)]
          linarith [hΛ_annulus q hq_nn hq_sub]
    exact hnn.mono fun x hx => by linarith
  exact ⟨u, hu_int, hu_rep, hu_nn.and hu_le_M, hu_le_M'⟩

/-! ### 5. Collinear segment geometry, reflection harmonicity, and Weyl gluing -/

private def e₁ : E3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
private def e₂ : E3 := EuclideanSpace.basisFun (Fin 3) ℝ 1

private lemma norm_e₁ : ‖e₁‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0

private lemma norm_e₂ : ‖e₂‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 1

private lemma inner_e₁_right (x : E3) : inner ℝ x e₁ = x 0 := by
  simp [e₁, EuclideanSpace.inner_single_right]

private lemma e₁_apply_zero : e₁ 0 = 1 := by simp [e₁]
private lemma e₁_apply_one : e₁ 1 = 0 := by simp [e₁]
private lemma e₂_apply_one : e₂ 1 = 1 := by simp [e₂]

/-- Nearest parameter on `[-d/2, d/2]` to `x 0`. -/
private def tProj (d : ℝ) (x : E3) : ℝ := max (-(d / 2)) (min (d / 2) (x 0))

/-- Nearest point on the segment `S₀ = [-d/2, d/2] · e₁` to `x`. -/
private def yProj (d : ℝ) (x : E3) : E3 := tProj d x • e₁

/-- Euclidean distance from `x` to the segment `S₀ = [-d/2, d/2] · e₁`. -/
private def distS₀ (d : ℝ) (x : E3) : ℝ := ‖x - yProj d x‖

private lemma tProj_mem_Icc {d : ℝ} (hd : 0 < d) (x : E3) :
    tProj d x ∈ Icc (-(d / 2)) (d / 2) := by
  unfold tProj
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma continuous_distS₀ (d : ℝ) : Continuous (distS₀ d) := by
  unfold distS₀ yProj tProj
  have hc0 : Continuous (fun x : E3 => x 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
  have htp : Continuous (fun x : E3 => max (-(d / 2)) (min (d / 2) (x 0))) :=
    continuous_const.max (continuous_const.min hc0)
  exact (continuous_id.sub (htp.smul continuous_const)).norm

private lemma inner_sub_yProj_nonneg {d : ℝ} (hd : 0 < d) (x : E3) {t : ℝ}
    (ht : t ∈ Icc (-(d / 2)) (d / 2)) :
    0 ≤ inner ℝ (x - yProj d x) (yProj d x - t • e₁) := by
  have hdiff : yProj d x - t • e₁ = (tProj d x - t) • e₁ := by
    unfold yProj; rw [sub_smul]
  rw [hdiff, inner_smul_right, inner_e₁_right]
  have hx0 : (x - yProj d x) 0 = x 0 - tProj d x := by
    simp [yProj, e₁_apply_zero]
  rw [hx0]
  unfold tProj
  rcases le_total (x 0) (-(d / 2)) with h1 | h1
  · have hm : min (d / 2) (x 0) = x 0 := min_eq_right (by linarith)
    rw [hm, max_eq_left h1]
    nlinarith [ht.1]
  · rcases le_total (x 0) (d / 2) with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1]; ring_nf; exact le_refl 0
    · rw [min_eq_left h2, max_eq_right (by linarith)]
      nlinarith [ht.2]

private lemma distS₀_le_norm_sub {d : ℝ} (hd : 0 < d) (x : E3) {t : ℝ}
    (ht : t ∈ Icc (-(d / 2)) (d / 2)) :
    distS₀ d x ≤ ‖x - t • e₁‖ := by
  have hsq : (distS₀ d x) ^ 2 ≤ ‖x - t • e₁‖ ^ 2 := by
    unfold distS₀
    have hsplit : x - t • e₁ = (x - yProj d x) + (yProj d x - t • e₁) := by abel
    rw [hsplit, norm_add_sq_real]
    have h1 := inner_sub_yProj_nonneg hd x ht
    have h2 : 0 ≤ ‖yProj d x - t • e₁‖ ^ 2 := sq_nonneg _
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma distS₀_sub_le {d : ℝ} (hd : 0 < d) (x y : E3) :
    distS₀ d x - distS₀ d y ≤ ‖x - y‖ := by
  have h1 : distS₀ d x ≤ ‖x - yProj d y‖ := distS₀_le_norm_sub hd x (tProj_mem_Icc hd y)
  have h2 : ‖x - yProj d y‖ ≤ ‖x - y‖ + ‖y - yProj d y‖ := by
    calc ‖x - yProj d y‖ = ‖(x - y) + (y - yProj d y)‖ := by abel_nf
      _ ≤ ‖x - y‖ + ‖y - yProj d y‖ := norm_add_le _ _
  unfold distS₀ at h1 h2 ⊢
  linarith

/-- Two-term polynomial `a · ξ(f₀) + b · ξ(g₁) ξ(g₂) ξ(g₃)` for reflection Cauchy--Schwarz. -/
private def twoTermPoly (a b : ℝ) (f₀ g₁ g₂ g₃ : RealTest) : FieldPoly where
  terms := 2
  coeff := fun k => match k with | ⟨0, _⟩ => a | ⟨1, _⟩ => b
  deg := fun k => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3
  tests := fun k => match k with
    | ⟨0, _⟩ => fun _ => f₀
    | ⟨1, _⟩ => fun j => match j with | ⟨0, _⟩ => g₁ | ⟨1, _⟩ => g₂ | ⟨2, _⟩ => g₃

private lemma twoTermPoly_eval (a b : ℝ) (f₀ g₁ g₂ g₃ : RealTest) (ξ : TemperedField) :
    (twoTermPoly a b f₀ g₁ g₂ g₃).eval ξ = a * ξ f₀ + b * (ξ g₁ * ξ g₂ * ξ g₃) := by
  unfold FieldPoly.eval twoTermPoly
  rw [Fin.sum_univ_two]
  simp only [Fin.prod_univ_one, Fin.prod_univ_three]

private lemma twoTermPoly_transform_eval (T : EuclideanMotion)
    (a b : ℝ) (f₀ g₁ g₂ g₃ : RealTest) (ξ : TemperedField) :
    ((twoTermPoly a b f₀ g₁ g₂ g₃).transform T).eval ξ =
      a * ξ (motionTest T f₀) +
        b * (ξ (motionTest T g₁) * ξ (motionTest T g₂) * ξ (motionTest T g₃)) := by
  unfold FieldPoly.eval FieldPoly.transform twoTermPoly
  rw [Fin.sum_univ_two]
  simp only [Fin.prod_univ_one, Fin.prod_univ_three]

private lemma twoTermPoly_supportedIn {U : Set E3} (a b : ℝ) {f₀ g₁ g₂ g₃ : RealTest}
    (hf₀ : HasCompactSupport (f₀ : E3 → ℝ) ∧ tsupport (f₀ : E3 → ℝ) ⊆ U)
    (hg₁ : HasCompactSupport (g₁ : E3 → ℝ) ∧ tsupport (g₁ : E3 → ℝ) ⊆ U)
    (hg₂ : HasCompactSupport (g₂ : E3 → ℝ) ∧ tsupport (g₂ : E3 → ℝ) ⊆ U)
    (hg₃ : HasCompactSupport (g₃ : E3 → ℝ) ∧ tsupport (g₃ : E3 → ℝ) ⊆ U) :
    (twoTermPoly a b f₀ g₁ g₂ g₃).SupportedIn U := by
  intro k j
  fin_cases k
  · exact hf₀
  · fin_cases j
    · exact hg₁
    · exact hg₂
    · exact hg₃

/-- Glue local `PDE3D.weyl_lemma_ball_E3` smooth harmonic representatives over an open set `Ω ⊆ B`. -/
private lemma exists_classical_harmonic_on_open
    {Ω : Set E3} (_hΩ_open : IsOpen Ω) (hΩ_sub : Ω ⊆ Metric.ball (0 : E3) (1 / 3))
    {u : E3 → ℝ} (hu_int : IntegrableOn u (Metric.ball (0 : E3) (1 / 3)) volume)
    {M M' : ℝ}
    (hu_B : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) (1 / 3))), 0 ≤ u x ∧ u x ≤ M)
    (hu_A : ∀ᵐ x ∂(volume.restrict {x : E3 | 1 / 5 < ‖x‖ ∧ ‖x‖ < 1 / 3}), u x ≤ M')
    (hweak_loc : ∀ x₀ ∈ Ω, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x₀ ρ ⊆ Ω ∧
      ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Metric.ball x₀ ρ →
        ∫ y in Metric.ball x₀ ρ, u y * Δ φ y = 0) :
    ∃ U : E3 → ℝ,
      (∀ x ∈ Ω, ContDiffAt ℝ ∞ U x ∧ Δ U x = 0) ∧
      (∀ x ∈ Ω, 0 ≤ U x ∧ U x ≤ M) ∧
      (∀ x ∈ Ω, 1 / 5 < ‖x‖ → U x ≤ M') ∧
      (∀ K : Set E3, IsCompact K → K ⊆ Ω → ∀ᵐ x ∂(volume.restrict K), U x = u x) := by
  classical
  -- For each x₀ ∈ Ω, extract a radius ρ > 0 and smooth harmonic U_loc on ball x₀ (ρ / 2)
  have hloc : ∀ x₀ ∈ Ω, ∃ (r : ℝ) (U_loc : E3 → ℝ),
      0 < r ∧ Metric.ball x₀ r ⊆ Ω ∧ ContDiff ℝ ∞ U_loc ∧
      (∀ x ∈ Metric.ball x₀ r, Δ U_loc x = 0) ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r)), U_loc x = u x := by
    intro x₀ hx₀
    obtain ⟨ρ, hρ, hball_sub, hweak⟩ := hweak_loc x₀ hx₀
    obtain ⟨U_loc, hU_diff, hU_harm, hU_ae⟩ :=
      weyl_lemma_ball_E3 hρ (hu_int.mono_set (hball_sub.trans hΩ_sub)) hweak
    exact ⟨ρ / 2, U_loc, half_pos hρ, (Metric.ball_subset_ball (by linarith)).trans hball_sub,
      hU_diff, hU_harm, hU_ae⟩
  -- Helper: two continuous functions that agree a.e. on an open set V agree everywhere on V
  have heq_on_open : ∀ {V : Set E3} {f g : E3 → ℝ}, IsOpen V → Continuous f → Continuous g →
      (∀ᵐ x ∂(volume.restrict V), f x = g x) → ∀ x ∈ V, f x = g x := by
    intro V f g hV hf hg hae x hx
    by_contra hne
    let W : Set E3 := V ∩ {y : E3 | f y ≠ g y}
    have hW_open : IsOpen W := hV.inter (isOpen_ne_fun hf hg)
    have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨x, hx, hne⟩
    have hW_zero : volume W = 0 := by
      rw [ae_restrict_iff' hV.measurableSet, ae_iff] at hae
      exact measure_mono_null (fun y ⟨hyV, hyne⟩ => fun h => hyne (h hyV)) hae
    exact hW_pos.ne' hW_zero
  -- Helper: if continuous f satisfies f ≤ c a.e. on open V, then f ≤ c everywhere on V
  have hle_on_open : ∀ {V : Set E3} {f : E3 → ℝ} {c : ℝ}, IsOpen V → Continuous f →
      (∀ᵐ x ∂(volume.restrict V), f x ≤ c) → ∀ x ∈ V, f x ≤ c := by
    intro V f c hV hf hae x hx
    by_contra hgt
    push Not at hgt
    let W : Set E3 := V ∩ {y : E3 | c < f y}
    have hW_open : IsOpen W := hV.inter (isOpen_lt continuous_const hf)
    have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨x, hx, hgt⟩
    have hW_zero : volume W = 0 := by
      rw [ae_restrict_iff' hV.measurableSet, ae_iff] at hae
      exact measure_mono_null (fun y ⟨hyV, hygt⟩ => fun h => not_le.mpr hygt (h hyV)) hae
    exact hW_pos.ne' hW_zero
  let rad : (x : E3) → x ∈ Ω → ℝ := fun x hx => Classical.choose (hloc x hx)
  let rep : (x : E3) → x ∈ Ω → (E3 → ℝ) := fun x hx => Classical.choose (Classical.choose_spec (hloc x hx))
  have hspec : ∀ (x : E3) (hx : x ∈ Ω),
      0 < rad x hx ∧ Metric.ball x (rad x hx) ⊆ Ω ∧ ContDiff ℝ ∞ (rep x hx) ∧
      (∀ z ∈ Metric.ball x (rad x hx), Δ (rep x hx) z = 0) ∧
      ∀ᵐ z ∂(volume.restrict (Metric.ball x (rad x hx))), rep x hx z = u z :=
    fun x hx => Classical.choose_spec (Classical.choose_spec (hloc x hx))
  -- Glued function U
  let U : E3 → ℝ := fun x => if hx : x ∈ Ω then rep x hx x else 0
  have hU_eq_rep : ∀ (x₀ : E3) (hx₀ : x₀ ∈ Ω),
      ∀ z ∈ Metric.ball x₀ (rad x₀ hx₀), U z = rep x₀ hx₀ z := by
    intro x₀ hx₀ z hz
    have hzΩ : z ∈ Ω := (hspec x₀ hx₀).2.1 hz
    change (if h : z ∈ Ω then rep z h z else 0) = rep x₀ hx₀ z
    simp only [hzΩ, ↓reduceDIte]
    let V : Set E3 := Metric.ball z (rad z hzΩ) ∩ Metric.ball x₀ (rad x₀ hx₀)
    have hV_open : IsOpen V := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hzV : z ∈ V := ⟨Metric.mem_ball_self (hspec z hzΩ).1, hz⟩
    have hae1 : ∀ᵐ y ∂(volume.restrict V), rep z hzΩ y = u y :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hspec z hzΩ).2.2.2.2
    have hae2 : ∀ᵐ y ∂(volume.restrict V), rep x₀ hx₀ y = u y :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hspec x₀ hx₀).2.2.2.2
    have hae12 : ∀ᵐ y ∂(volume.restrict V), rep z hzΩ y = rep x₀ hx₀ y :=
      hae1.and hae2 |>.mono fun y ⟨h1, h2⟩ => h1.trans h2.symm
    exact heq_on_open hV_open (hspec z hzΩ).2.2.1.continuous (hspec x₀ hx₀).2.2.1.continuous hae12 z hzV
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hev : U =ᶠ[𝓝 x] rep x hx := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hspec x hx).1)] with z hz
      exact hU_eq_rep x hx z hz
    refine ⟨(hspec x hx).2.2.1.contDiffAt.congr_of_eventuallyEq hev, ?_⟩
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis U (EuclideanSpace.basisFun (Fin 3) ℝ)]
    dsimp only
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev 2).self_of_nhds]
    have hrep0 : Δ (rep x hx) x = 0 := (hspec x hx).2.2.2.1 x (Metric.mem_ball_self (hspec x hx).1)
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (rep x hx) (EuclideanSpace.basisFun (Fin 3) ℝ)] at hrep0
    exact hrep0
  · intro x hx
    have hsubB : Metric.ball x (rad x hx) ⊆ Metric.ball (0 : E3) (1 / 3) :=
      (hspec x hx).2.1.trans hΩ_sub
    have hae_B : ∀ᵐ y ∂(volume.restrict (Metric.ball x (rad x hx))), 0 ≤ rep x hx y ∧ rep x hx y ≤ M := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hsubB hu_B
      filter_upwards [h1, (hspec x hx).2.2.2.2] with y ⟨hnn, hle⟩ heq
      rw [heq]; exact ⟨hnn, hle⟩
    have hnn_pt : -rep x hx x ≤ 0 :=
      hle_on_open Metric.isOpen_ball (hspec x hx).2.2.1.continuous.neg
        (hae_B.mono fun y hy => by change -(rep x hx y) ≤ 0; linarith [hy.1])
        x (Metric.mem_ball_self (hspec x hx).1)
    have hle_pt : rep x hx x ≤ M :=
      hle_on_open Metric.isOpen_ball (hspec x hx).2.2.1.continuous
        (hae_B.mono fun y hy => hy.2) x (Metric.mem_ball_self (hspec x hx).1)
    have hUx : U x = rep x hx x := hU_eq_rep x hx x (Metric.mem_ball_self (hspec x hx).1)
    rw [hUx]; exact ⟨by linarith, hle_pt⟩
  · intro x hx hnorm
    let A : Set E3 := {y : E3 | 1 / 5 < ‖y‖ ∧ ‖y‖ < 1 / 3}
    let V : Set E3 := Metric.ball x (rad x hx) ∩ A
    have hA_open : IsOpen A :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hV_open : IsOpen V := Metric.isOpen_ball.inter hA_open
    have hxA : x ∈ A := ⟨hnorm, by simpa [Metric.mem_ball, dist_zero_right] using hΩ_sub hx⟩
    have hxV : x ∈ V := ⟨Metric.mem_ball_self (hspec x hx).1, hxA⟩
    have hae_V : ∀ᵐ y ∂(volume.restrict V), rep x hx y ≤ M' := by
      have h1 := ae_restrict_of_ae_restrict_of_subset (s := V) inter_subset_right hu_A
      have h2 := ae_restrict_of_ae_restrict_of_subset (s := V) inter_subset_left (hspec x hx).2.2.2.2
      filter_upwards [h1, h2] with y hle heq
      rwa [heq]
    have hle_pt : rep x hx x ≤ M' :=
      hle_on_open hV_open (hspec x hx).2.2.1.continuous hae_V x hxV
    rwa [hU_eq_rep x hx x (Metric.mem_ball_self (hspec x hx).1)]
  · intro K hK hK_sub
    -- Compact K ⊆ Ω is covered by finitely many balls ball x (rad x hx)
    have hcover : K ⊆ ⋃ x : Ω, Metric.ball (x : E3) (rad x.1 x.2) := fun z hz =>
      mem_iUnion.mpr ⟨⟨z, hK_sub hz⟩, Metric.mem_ball_self (hspec z (hK_sub hz)).1⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover
      (fun x : Ω => Metric.ball (x : E3) (rad x.1 x.2))
      (fun _ => Metric.isOpen_ball) hcover
    have hmeas_bi : MeasurableSet (⋃ x ∈ t, Metric.ball (x : E3) (rad x.1 x.2)) :=
      MeasurableSet.biUnion t.countable_toSet fun _ _ => Metric.isOpen_ball.measurableSet
    have hall : ∀ᵐ z ∂(volume.restrict (⋃ x ∈ t, Metric.ball (x : E3) (rad x.1 x.2))), U z = u z := by
      rw [ae_restrict_iff' hmeas_bi]
      have heach : ∀ x : Ω, ∀ᵐ z ∂volume, z ∈ Metric.ball (x : E3) (rad x.1 x.2) → U z = u z := by
        intro x
        rw [← ae_restrict_iff' Metric.isOpen_ball.measurableSet]
        have hae_rep := (hspec x.1 x.2).2.2.2.2
        rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet] at hae_rep ⊢
        filter_upwards [hae_rep] with z hz hzb
        rw [hU_eq_rep x.1 x.2 z hzb]
        exact hz hzb
      have hfin : ∀ᵐ z ∂volume, ∀ x ∈ t, z ∈ Metric.ball (x : E3) (rad x.1 x.2) → U z = u z :=
        (ae_ball_iff t.countable_toSet).mpr fun x _ => heach x
      filter_upwards [hfin] with z hz hmem
      simp only [mem_iUnion, exists_prop] at hmem
      obtain ⟨x, hxt, hzx⟩ := hmem
      exact hz x hxt hzx
    exact ae_restrict_of_ae_restrict_of_subset ht hall

/-! ### 6. Segment potential barrier `p(x) = ∫_{-d/2}^{d/2} ‖x - t e₁‖⁻¹ dt` -/

private def segPot (d : ℝ) (x : E3) : ℝ :=
  ∫ t in (-(d / 2))..(d / 2), ‖x - t • e₁‖⁻¹

private lemma segPot_nonneg {d : ℝ} (hd : 0 < d) (x : E3) : 0 ≤ segPot d x :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ => inv_nonneg.mpr (norm_nonneg _)

/-- Coordinate projection `x ↦ x i` as a continuous linear functional `E3 →L[ℝ] ℝ`. -/
private def projE3 (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma projE3_apply (i : Fin 3) (x : E3) : projE3 i x = x i := rfl

private lemma norm_projE3_le (i : Fin 3) : ‖projE3 i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, projE3_apply, Real.norm_eq_abs]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- Explicit Fréchet derivative of `x ↦ ‖x - c‖⁻¹` in `E3 →L[ℝ] ℝ`. -/
private def invNormFDeriv1 (y : E3) : E3 →L[ℝ] ℝ :=
  ∑ i : Fin 3, (-(‖y‖ ^ (-3 : ℝ)) * y i) • projE3 i

private lemma invNormFDeriv1_apply (y v : E3) :
    invNormFDeriv1 y v = -(‖y‖ ^ (-3 : ℝ)) * inner ℝ y v := by
  unfold invNormFDeriv1
  rw [Fin.sum_univ_three]
  change -(‖y‖ ^ (-3 : ℝ)) * y 0 * v 0 + -(‖y‖ ^ (-3 : ℝ)) * y 1 * v 1 +
      -(‖y‖ ^ (-3 : ℝ)) * y 2 * v 2 = -(‖y‖ ^ (-3 : ℝ)) * inner ℝ y v
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma hasFDerivAt_rpow_norm_sq_sub {x₀ c : E3} (hy : x₀ - c ≠ 0) (p : ℝ) :
    HasFDerivAt (fun x : E3 => ‖x - c‖ ^ (2 * p))
      (∑ i : Fin 3, (2 * p * ‖x₀ - c‖ ^ (2 * p - 2) * (x₀ - c) i) • projE3 i) x₀ := by
  let y : E3 := x₀ - c
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hEq : (fun x : E3 => ‖x - c‖ ^ (2 * p)) =
      fun x : E3 => (inner ℝ (x - c) (x - c)) ^ p := by
    ext x
    rw [real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖x - c‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    norm_cast
  rw [hEq]
  have hsub : HasFDerivAt (fun x : E3 => x - c) (ContinuousLinearMap.id ℝ E3) x₀ :=
    (hasFDerivAt_id x₀).sub_const c
  have hinner : HasFDerivAt (fun x : E3 => inner ℝ (x - c) (x - c))
      ((2 : ℝ) • innerSL ℝ y) x₀ := by
    have h1 := hsub.inner ℝ hsub
    have hderiv_eq : fderivInnerCLM ℝ (x₀ - c, x₀ - c) ∘L
        (ContinuousLinearMap.id ℝ E3).prod (ContinuousLinearMap.id ℝ E3) = (2 : ℝ) • innerSL ℝ y := by
      ext v
      change inner ℝ (x₀ - c) v + inner ℝ v (x₀ - c) = 2 * inner ℝ (x₀ - c) v
      rw [real_inner_comm v (x₀ - c)]; ring
    rwa [hderiv_eq] at h1
  have hrpow : HasDerivAt (fun r : ℝ => r ^ p) (p * (inner ℝ y y) ^ (p - 1)) (inner ℝ y y) := by
    have hpos : 0 < inner ℝ y y := by rw [real_inner_self_eq_norm_sq]; positivity
    exact Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hcomp_raw := hrpow.comp_hasFDerivAt x₀ hinner
  have hcomp : HasFDerivAt (fun x : E3 => (inner ℝ (x - c) (x - c)) ^ p)
      ((p * (inner ℝ y y) ^ (p - 1)) • ((2 : ℝ) • innerSL ℝ y)) x₀ := hcomp_raw
  have hderiv_eq2 : (p * (inner ℝ y y) ^ (p - 1)) • ((2 : ℝ) • innerSL ℝ y) =
      ∑ i : Fin 3, (2 * p * ‖y‖ ^ (2 * p - 2) * y i) • projE3 i := by
    ext v
    rw [Fin.sum_univ_three]
    change (p * (inner ℝ y y) ^ (p - 1)) * (2 * inner ℝ y v) =
      (2 * p * ‖y‖ ^ (2 * p - 2) * y 0) * v 0 + (2 * p * ‖y‖ ^ (2 * p - 2) * y 1) * v 1 +
      (2 * p * ‖y‖ ^ (2 * p - 2) * y 2) * v 2
    rw [real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    have hpow : (‖y‖ ^ 2) ^ (p - 1) = ‖y‖ ^ (2 * p - 2) := by
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hny.le]
      congr 1; ring
    rw [hpow]; ring
  rwa [hderiv_eq2] at hcomp

private lemma hasFDerivAt_invNorm_sub {x₀ c : E3} (hy : x₀ - c ≠ 0) :
    HasFDerivAt (fun x : E3 => ‖x - c‖⁻¹) (invNormFDeriv1 (x₀ - c)) x₀ := by
  have h1 := hasFDerivAt_rpow_norm_sq_sub hy (-(1 / 2 : ℝ))
  have hEq : (fun x : E3 => ‖x - c‖ ^ (2 * (-(1 / 2 : ℝ)))) = fun x : E3 => ‖x - c‖⁻¹ := by
    ext x
    have : 2 * (-(1 / 2 : ℝ)) = -1 := by norm_num
    rw [this, Real.rpow_neg_one]
  rw [hEq] at h1
  have hderiv : (∑ i : Fin 3, (2 * -(1 / 2 : ℝ) * ‖x₀ - c‖ ^ (2 * -(1 / 2 : ℝ) - 2) * (x₀ - c) i) • projE3 i) =
      invNormFDeriv1 (x₀ - c) := by
    unfold invNormFDeriv1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have : 2 * (-(1 / 2 : ℝ)) - 2 = -3 := by norm_num
    rw [this]; ring
  rwa [hderiv] at h1

private lemma norm_invNormFDeriv1_le {y : E3} (hy : y ≠ 0) :
    ‖invNormFDeriv1 y‖ ≤ ‖y‖ ^ (-2 : ℝ) := by
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hny.le _) fun v => ?_
  rw [invNormFDeriv1_apply, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (Real.rpow_nonneg hny.le _)]
  calc ‖y‖ ^ (-3 : ℝ) * |inner ℝ y v| ≤ ‖y‖ ^ (-3 : ℝ) * (‖y‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y v) (Real.rpow_nonneg hny.le _)
    _ = (‖y‖ ^ (-3 : ℝ) * ‖y‖ ^ (1 : ℝ)) * ‖v‖ := by rw [Real.rpow_one]; ring
    _ = ‖y‖ ^ (-2 : ℝ) * ‖v‖ := by rw [← Real.rpow_add hny]; norm_num

/-- Scalar entry `(i, j)` of the Hessian of `x ↦ ‖x‖⁻¹`: `3 ‖y‖⁻⁵ y_i y_j - δ_{ij} ‖y‖⁻³`. -/
private def invNormHess (i j : Fin 3) (y : E3) : ℝ :=
  3 * ‖y‖ ^ (-5 : ℝ) * y i * y j - if i = j then ‖y‖ ^ (-3 : ℝ) else 0

/-- Fréchet derivative of the `i`-th partial derivative `x ↦ -(‖x - c‖⁻³) (x - c)_i` in `E3 →L[ℝ] ℝ`. -/
private def invNormPartialFDeriv (i : Fin 3) (y : E3) : E3 →L[ℝ] ℝ :=
  ∑ j : Fin 3, (invNormHess i j y) • projE3 j

private lemma hasFDerivAt_invNormPartial_sub (i : Fin 3) {x₀ c : E3} (hy : x₀ - c ≠ 0) :
    HasFDerivAt (fun x : E3 => -(‖x - c‖ ^ (-3 : ℝ)) * (x - c) i)
      (invNormPartialFDeriv i (x₀ - c)) x₀ := by
  have hscalar : HasFDerivAt (fun x : E3 => -(‖x - c‖ ^ (-3 : ℝ)))
      (∑ j : Fin 3, (3 * ‖x₀ - c‖ ^ (-5 : ℝ) * (x₀ - c) j) • projE3 j) x₀ := by
    have h1 : HasFDerivAt (fun x : E3 => -(‖x - c‖ ^ (2 * (-(3 / 2 : ℝ)))))
        (-(∑ j : Fin 3, (2 * -(3 / 2 : ℝ) * ‖x₀ - c‖ ^ (2 * -(3 / 2 : ℝ) - 2) * (x₀ - c) j) • projE3 j)) x₀ :=
      (hasFDerivAt_rpow_norm_sq_sub hy (-(3 / 2 : ℝ))).neg
    have hEq : (fun x : E3 => -(‖x - c‖ ^ (2 * (-(3 / 2 : ℝ))))) =
        fun x : E3 => -(‖x - c‖ ^ (-3 : ℝ)) := by
      ext x; congr 2; norm_num
    rw [hEq] at h1
    have hd : -(∑ j : Fin 3, (2 * -(3 / 2 : ℝ) * ‖x₀ - c‖ ^ (2 * -(3 / 2 : ℝ) - 2) * (x₀ - c) j) • projE3 j) =
        ∑ j : Fin 3, (3 * ‖x₀ - c‖ ^ (-5 : ℝ) * (x₀ - c) j) • projE3 j := by
      ext v
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      have h5 : 2 * -(3 / 2 : ℝ) - 2 = -5 := by norm_num
      change -((2 * -(3 / 2 : ℝ) * ‖x₀ - c‖ ^ (2 * -(3 / 2 : ℝ) - 2) * (x₀ - c) 0) * v 0 +
          (2 * -(3 / 2 : ℝ) * ‖x₀ - c‖ ^ (2 * -(3 / 2 : ℝ) - 2) * (x₀ - c) 1) * v 1 +
          (2 * -(3 / 2 : ℝ) * ‖x₀ - c‖ ^ (2 * -(3 / 2 : ℝ) - 2) * (x₀ - c) 2) * v 2) =
        (3 * ‖x₀ - c‖ ^ (-5 : ℝ) * (x₀ - c) 0) * v 0 +
          (3 * ‖x₀ - c‖ ^ (-5 : ℝ) * (x₀ - c) 1) * v 1 +
          (3 * ‖x₀ - c‖ ^ (-5 : ℝ) * (x₀ - c) 2) * v 2
      rw [h5]; ring
    rwa [hd] at h1
  have hcoord : HasFDerivAt (fun x : E3 => (x - c) i) (projE3 i) x₀ := by
    have hsub : HasFDerivAt (fun x : E3 => x - c) (ContinuousLinearMap.id ℝ E3) x₀ :=
      (hasFDerivAt_id x₀).sub_const c
    have hcomp := (projE3 i).hasFDerivAt.comp x₀ hsub
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  have hmul := hscalar.mul hcoord
  have hd_eq : (-(‖x₀ - c‖ ^ (-3 : ℝ))) • projE3 i +
      ((x₀ - c) i) • (∑ j : Fin 3, (3 * ‖x₀ - c‖ ^ (-5 : ℝ) * (x₀ - c) j) • projE3 j) =
      invNormPartialFDeriv i (x₀ - c) := by
    ext v
    unfold invNormPartialFDeriv invNormHess
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    change -(‖x₀ - c‖ ^ (-3 : ℝ)) * v i +
        (x₀ - c) i * ((3 * ‖x₀ - c‖ ^ (-5 : ℝ) * (x₀ - c) 0) * v 0 +
          (3 * ‖x₀ - c‖ ^ (-5 : ℝ) * (x₀ - c) 1) * v 1 +
          (3 * ‖x₀ - c‖ ^ (-5 : ℝ) * (x₀ - c) 2) * v 2) =
      (3 * ‖x₀ - c‖ ^ (-5 : ℝ) * (x₀ - c) i * (x₀ - c) 0 - if i = 0 then ‖x₀ - c‖ ^ (-3 : ℝ) else 0) * v 0 +
        (3 * ‖x₀ - c‖ ^ (-5 : ℝ) * (x₀ - c) i * (x₀ - c) 1 - if i = 1 then ‖x₀ - c‖ ^ (-3 : ℝ) else 0) * v 1 +
        (3 * ‖x₀ - c‖ ^ (-5 : ℝ) * (x₀ - c) i * (x₀ - c) 2 - if i = 2 then ‖x₀ - c‖ ^ (-3 : ℝ) else 0) * v 2
    fin_cases i <;> simp <;> ring
  rwa [hd_eq] at hmul

private lemma norm_invNormPartialFDeriv_le (i : Fin 3) {y : E3} (hy : y ≠ 0) :
    ‖invNormPartialFDeriv i y‖ ≤ 12 * ‖y‖ ^ (-3 : ℝ) := by
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  unfold invNormPartialFDeriv invNormHess
  rw [Fin.sum_univ_three]
  change |(3 * ‖y‖ ^ (-5 : ℝ) * y i * y 0 - if i = 0 then ‖y‖ ^ (-3 : ℝ) else 0) * v 0 +
      (3 * ‖y‖ ^ (-5 : ℝ) * y i * y 1 - if i = 1 then ‖y‖ ^ (-3 : ℝ) else 0) * v 1 +
      (3 * ‖y‖ ^ (-5 : ℝ) * y i * y 2 - if i = 2 then ‖y‖ ^ (-3 : ℝ) else 0) * v 2| ≤
    12 * ‖y‖ ^ (-3 : ℝ) * ‖v‖
  have hterm : ∀ j : Fin 3,
      |(3 * ‖y‖ ^ (-5 : ℝ) * y i * y j - if i = j then ‖y‖ ^ (-3 : ℝ) else 0) * v j| ≤
        (3 * ‖y‖ ^ (-3 : ℝ) + ‖y‖ ^ (-3 : ℝ)) * ‖v‖ := fun j => by
    have hyi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    have hyj : |y j| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j
    have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
    rw [abs_mul]
    have h1 : |3 * ‖y‖ ^ (-5 : ℝ) * y i * y j - if i = j then ‖y‖ ^ (-3 : ℝ) else 0| ≤
        3 * ‖y‖ ^ (-3 : ℝ) + ‖y‖ ^ (-3 : ℝ) := by
      have ha : |3 * ‖y‖ ^ (-5 : ℝ) * y i * y j| ≤ 3 * ‖y‖ ^ (-3 : ℝ) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
          abs_of_nonneg (Real.rpow_nonneg hny.le _)]
        calc 3 * ‖y‖ ^ (-5 : ℝ) * |y i| * |y j|
            ≤ 3 * ‖y‖ ^ (-5 : ℝ) * ‖y‖ * ‖y‖ := by
              have h1 := mul_le_mul_of_nonneg_left hyi (by positivity : 0 ≤ 3 * ‖y‖ ^ (-5 : ℝ))
              exact mul_le_mul h1 hyj (abs_nonneg _) (by positivity)
          _ = 3 * (‖y‖ ^ (-5 : ℝ) * ‖y‖ ^ (2 : ℝ)) := by
              rw [Real.rpow_two]; ring
          _ = 3 * ‖y‖ ^ (-3 : ℝ) := by rw [← Real.rpow_add hny]; norm_num
      have hb : |(if i = j then ‖y‖ ^ (-3 : ℝ) else 0)| ≤ ‖y‖ ^ (-3 : ℝ) := by
        by_cases hij : i = j <;> simp [hij]
      exact (abs_sub _ _).trans (add_le_add ha hb)
    exact mul_le_mul h1 hvj (abs_nonneg _) (by positivity)
  have ht0 := hterm 0
  have ht1 := hterm 1
  have ht2 := hterm 2
  have htri1 := abs_add_le
    ((3 * ‖y‖ ^ (-5 : ℝ) * y i * y 0 - if i = 0 then ‖y‖ ^ (-3 : ℝ) else 0) * v 0 +
      (3 * ‖y‖ ^ (-5 : ℝ) * y i * y 1 - if i = 1 then ‖y‖ ^ (-3 : ℝ) else 0) * v 1)
    ((3 * ‖y‖ ^ (-5 : ℝ) * y i * y 2 - if i = 2 then ‖y‖ ^ (-3 : ℝ) else 0) * v 2)
  have htri2 := abs_add_le
    ((3 * ‖y‖ ^ (-5 : ℝ) * y i * y 0 - if i = 0 then ‖y‖ ^ (-3 : ℝ) else 0) * v 0)
    ((3 * ‖y‖ ^ (-5 : ℝ) * y i * y 1 - if i = 1 then ‖y‖ ^ (-3 : ℝ) else 0) * v 1)
  linarith

/-- Segment potential `p(x) = ∫_{-d/2}^{d/2} ‖x - t e₁‖⁻¹ dt` is `C²` and harmonic off `S₀`. -/
private lemma segPot_harmonic_off_segment {d : ℝ} (hd : 0 < d) {x₀ : E3}
    (hx₀ : 0 < distS₀ d x₀) :
    ContDiffAt ℝ 2 (segPot d) x₀ ∧ Δ (segPot d) x₀ = 0 := by
  let δ : ℝ := distS₀ d x₀
  let s : Set E3 := Metric.ball x₀ (δ / 2)
  have hs_nhds : s ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (half_pos hx₀)
  have hsep : ∀ x ∈ s, ∀ t ∈ Icc (-(d / 2)) (d / 2), δ / 2 ≤ ‖x - t • e₁‖ := by
    intro x hx t ht
    have h1 : δ ≤ ‖x₀ - t • e₁‖ := distS₀_le_norm_sub hd x₀ ht
    have h2 : ‖x₀ - x‖ < δ / 2 := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hx; exact hx
    have htri : ‖x₀ - t • e₁‖ ≤ ‖x₀ - x‖ + ‖x - t • e₁‖ := by
      calc ‖x₀ - t • e₁‖ = ‖(x₀ - x) + (x - t • e₁)‖ := by abel_nf
        _ ≤ ‖x₀ - x‖ + ‖x - t • e₁‖ := norm_add_le _ _
    linarith
  have hne : ∀ x ∈ s, ∀ t ∈ Icc (-(d / 2)) (d / 2), x - t • e₁ ≠ 0 := fun x hx t ht h0 => by
    have := hsep x hx t ht
    rw [h0, norm_zero] at this
    linarith
  have huIoc : uIoc (-(d / 2)) (d / 2) = Ioc (-(d / 2)) (d / 2) := uIoc_of_le (by linarith)
  have hcont_F : ∀ x ∈ s, ContinuousOn (fun t : ℝ => ‖x - t • e₁‖⁻¹) (Icc (-(d / 2)) (d / 2)) :=
    fun x hx => ContinuousOn.inv₀
      (f := fun t : ℝ => ‖x - t • e₁‖)
      ((continuous_const.sub (continuous_id.smul continuous_const)).norm.continuousOn)
      fun t ht => norm_ne_zero_iff.mpr (hne x hx t ht)
  have hcont_part : ∀ (i : Fin 3) (x : E3), x ∈ s →
      ContinuousOn (fun t : ℝ => -(‖x - t • e₁‖ ^ (-3 : ℝ)) * (x - t • e₁) i)
        (Icc (-(d / 2)) (d / 2)) := fun i x hx => by
    have hc_y : Continuous (fun t : ℝ => x - t • e₁) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hr3 : ContinuousOn (fun t : ℝ => -(‖x - t • e₁‖ ^ (-3 : ℝ))) (Icc (-(d / 2)) (d / 2)) :=
      (ContinuousOn.rpow_const hc_y.norm.continuousOn
        fun t ht => Or.inl (norm_ne_zero_iff.mpr (hne x hx t ht))).neg
    exact hr3.mul (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hc_y).continuousOn)
  have hcont_hess : ∀ (i j : Fin 3) (x : E3), x ∈ s →
      ContinuousOn (fun t : ℝ => invNormHess i j (x - t • e₁)) (Icc (-(d / 2)) (d / 2)) := by
    intro i j x hx
    unfold invNormHess
    have hc_y : Continuous (fun t : ℝ => x - t • e₁) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hr5 : ContinuousOn (fun t : ℝ => 3 * ‖x - t • e₁‖ ^ (-5 : ℝ)) (Icc (-(d / 2)) (d / 2)) :=
      continuousOn_const.mul (ContinuousOn.rpow_const hc_y.norm.continuousOn
        fun t ht => Or.inl (norm_ne_zero_iff.mpr (hne x hx t ht)))
    have hci : Continuous (fun t : ℝ => (x - t • e₁) i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hc_y
    have hcj : Continuous (fun t : ℝ => (x - t • e₁) j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp hc_y
    have hr3 : ContinuousOn (fun t : ℝ => if i = j then ‖x - t • e₁‖ ^ (-3 : ℝ) else 0)
        (Icc (-(d / 2)) (d / 2)) := by
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        exact ContinuousOn.rpow_const hc_y.norm.continuousOn
          fun t ht => Or.inl (norm_ne_zero_iff.mpr (hne x hx t ht))
      · simp only [hij, ↓reduceIte]; exact continuousOn_const
    exact ((hr5.mul hci.continuousOn).mul hcj.continuousOn).sub hr3
  -- Scalar first and second partial integrals on s (all ℝ-valued!)
  let g : Fin 3 → E3 → ℝ := fun i x =>
    ∫ t in (-(d / 2))..(d / 2), -(‖x - t • e₁‖ ^ (-3 : ℝ)) * (x - t • e₁) i
  let h : Fin 3 → Fin 3 → E3 → ℝ := fun i j x =>
    ∫ t in (-(d / 2))..(d / 2), invNormHess i j (x - t • e₁)
  let f' : E3 → E3 →L[ℝ] ℝ := fun x => ∑ i : Fin 3, (g i x) • projE3 i
  let g' : Fin 3 → E3 → E3 →L[ℝ] ℝ := fun i x => ∑ j : Fin 3, (h i j x) • projE3 j
  -- Step A: HasFDerivAt (segPot d) (f' x) x for all x ∈ s
  have hderiv1 : ∀ x ∈ s, HasFDerivAt (segPot d) (f' x) x := by
    intro x hx
    have hsx : s ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
    have hraw := hasFDerivAt_integral_of_dominated_of_fderiv_le''
      (μ := volume) (a := -(d / 2)) (b := d / 2)
      (F := fun y t => ‖y - t • e₁‖⁻¹)
      (F' := fun y t => invNormFDeriv1 (y - t • e₁))
      (bound := fun _ => (δ / 2) ^ (-2 : ℝ)) hsx
      (by
        filter_upwards [hsx] with y hy
        rw [huIoc]
        exact ((hcont_F y hy).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((hcont_F x hx).intervalIntegrable_of_Icc (by linarith))
      (by
        rw [huIoc]
        have hc : ContinuousOn (fun t : ℝ => invNormFDeriv1 (x - t • e₁)) (Icc (-(d / 2)) (d / 2)) := by
          unfold invNormFDeriv1
          simp_rw [Fin.sum_univ_three]
          exact (((hcont_part 0 x hx).smul continuousOn_const).add
            ((hcont_part 1 x hx).smul continuousOn_const)).add
            ((hcont_part 2 x hx).smul continuousOn_const)
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (by
        rw [ae_restrict_iff' (by rw [huIoc]; exact measurableSet_Ioc)]
        refine Eventually.of_forall fun t ht y hy => ?_
        rw [huIoc] at ht
        have hts : t ∈ Icc (-(d / 2)) (d / 2) := Ioc_subset_Icc_self ht
        refine (norm_invNormFDeriv1_le (hne y hy t hts)).trans ?_
        rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (half_pos hx₀).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hx₀) 2)
          (Real.rpow_le_rpow (half_pos hx₀).le (hsep y hy t hts) (by norm_num)))
      intervalIntegrable_const
      (by
        rw [ae_restrict_iff' (by rw [huIoc]; exact measurableSet_Ioc)]
        refine Eventually.of_forall fun t ht y hy => ?_
        rw [huIoc] at ht
        exact hasFDerivAt_invNorm_sub (hne y hy t (Ioc_subset_Icc_self ht)))
    have hf'_eq : (∫ t in (-(d / 2))..(d / 2), invNormFDeriv1 (x - t • e₁)) = f' x := by
      unfold invNormFDeriv1
      dsimp only [f']
      simp_rw [Fin.sum_univ_three]
      have hi : ∀ i : Fin 3, IntervalIntegrable
          (fun t : ℝ => (-(‖x - t • e₁‖ ^ (-3 : ℝ)) * (x - t • e₁) i) • projE3 i)
          volume (-(d / 2)) (d / 2) := fun i =>
        ((hcont_part i x hx).smul continuousOn_const).intervalIntegrable_of_Icc (by linarith)
      rw [intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2),
        intervalIntegral.integral_add (hi 0) (hi 1),
        intervalIntegral.integral_smul_const,
        intervalIntegral.integral_smul_const,
        intervalIntegral.integral_smul_const]
    rwa [hf'_eq] at hraw
  -- Step B: For each i, HasFDerivAt (g i) (g' i x) x for all x ∈ s
  have hderiv2 : ∀ (i : Fin 3), ∀ x ∈ s, HasFDerivAt (g i) (g' i x) x := by
    intro i x hx
    have hsx : s ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
    have hraw := hasFDerivAt_integral_of_dominated_of_fderiv_le''
      (μ := volume) (a := -(d / 2)) (b := d / 2)
      (F := fun y t => -(‖y - t • e₁‖ ^ (-3 : ℝ)) * (y - t • e₁) i)
      (F' := fun y t => invNormPartialFDeriv i (y - t • e₁))
      (bound := fun _ => 12 * (δ / 2) ^ (-3 : ℝ)) hsx
      (by
        filter_upwards [hsx] with y hy
        rw [huIoc]
        exact ((hcont_part i y hy).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((hcont_part i x hx).intervalIntegrable_of_Icc (by linarith))
      (by
        rw [huIoc]
        have hc : ContinuousOn (fun t : ℝ => invNormPartialFDeriv i (x - t • e₁))
            (Icc (-(d / 2)) (d / 2)) := by
          unfold invNormPartialFDeriv
          simp_rw [Fin.sum_univ_three]
          exact (((hcont_hess i 0 x hx).smul continuousOn_const).add
            ((hcont_hess i 1 x hx).smul continuousOn_const)).add
            ((hcont_hess i 2 x hx).smul continuousOn_const)
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (by
        rw [ae_restrict_iff' (by rw [huIoc]; exact measurableSet_Ioc)]
        refine Eventually.of_forall fun t ht y hy => ?_
        rw [huIoc] at ht
        have hts : t ∈ Icc (-(d / 2)) (d / 2) := Ioc_subset_Icc_self ht
        refine (norm_invNormPartialFDeriv_le i (hne y hy t hts)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (half_pos hx₀).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hx₀) 3)
          (Real.rpow_le_rpow (half_pos hx₀).le (hsep y hy t hts) (by norm_num)))
      intervalIntegrable_const
      (by
        rw [ae_restrict_iff' (by rw [huIoc]; exact measurableSet_Ioc)]
        refine Eventually.of_forall fun t ht y hy => ?_
        rw [huIoc] at ht
        exact hasFDerivAt_invNormPartial_sub i (hne y hy t (Ioc_subset_Icc_self ht)))
    have hg'_eq : (∫ t in (-(d / 2))..(d / 2), invNormPartialFDeriv i (x - t • e₁)) = g' i x := by
      unfold invNormPartialFDeriv
      dsimp only [g']
      simp_rw [Fin.sum_univ_three]
      have hj : ∀ j : Fin 3, IntervalIntegrable
          (fun t : ℝ => (invNormHess i j (x - t • e₁)) • projE3 j)
          volume (-(d / 2)) (d / 2) := fun j =>
        ((hcont_hess i j x hx).smul continuousOn_const).intervalIntegrable_of_Icc (by linarith)
      rw [intervalIntegral.integral_add ((hj 0).add (hj 1)) (hj 2),
        intervalIntegral.integral_add (hj 0) (hj 1),
        intervalIntegral.integral_smul_const,
        intervalIntegral.integral_smul_const,
        intervalIntegral.integral_smul_const]
    rwa [hg'_eq] at hraw
  -- Step C: Each scalar h i j is ContinuousOn s (pure ℝ-valued dominated continuity!)
  have hcont_h : ∀ (i j : Fin 3), ContinuousOn (h i j) s := by
    intro i j x hx
    have hsx : s ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
    have hEq : h i j = fun y => ∫ t in Ioc (-(d / 2)) (d / 2), invNormHess i j (y - t • e₁) :=
      funext fun y => intervalIntegral.integral_of_le (by linarith)
    refine ContinuousAt.continuousWithinAt ?_
    rw [hEq]
    refine continuousAt_of_dominated (bound := fun _ => 4 * (δ / 2) ^ (-3 : ℝ)) ?_ ?_ ?_ ?_
    · filter_upwards [hsx] with y hy
      exact ((hcont_hess i j y hy).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hsx] with y hy
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t ht => ?_
      have hts : t ∈ Icc (-(d / 2)) (d / 2) := Ioc_subset_Icc_self ht
      let z : E3 := y - t • e₁
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr (hne y hy t hts)
      have hzi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
      have hzj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
      change |3 * ‖z‖ ^ (-5 : ℝ) * z i * z j - if i = j then ‖z‖ ^ (-3 : ℝ) else 0| ≤
        4 * (δ / 2) ^ (-3 : ℝ)
      have ha : |3 * ‖z‖ ^ (-5 : ℝ) * z i * z j| ≤ 3 * ‖z‖ ^ (-3 : ℝ) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
          abs_of_nonneg (Real.rpow_nonneg hnz.le _)]
        calc 3 * ‖z‖ ^ (-5 : ℝ) * |z i| * |z j|
            ≤ 3 * ‖z‖ ^ (-5 : ℝ) * ‖z‖ * ‖z‖ := by
              have h1 := mul_le_mul_of_nonneg_left hzi (by positivity : 0 ≤ 3 * ‖z‖ ^ (-5 : ℝ))
              exact mul_le_mul h1 hzj (abs_nonneg _) (by positivity)
          _ = 3 * (‖z‖ ^ (-5 : ℝ) * ‖z‖ ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
          _ = 3 * ‖z‖ ^ (-3 : ℝ) := by rw [← Real.rpow_add hnz]; norm_num
      have hb : |(if i = j then ‖z‖ ^ (-3 : ℝ) else 0)| ≤ ‖z‖ ^ (-3 : ℝ) := by
        by_cases hij : i = j <;> simp [hij]
      have hz3 : ‖z‖ ^ (-3 : ℝ) ≤ (δ / 2) ^ (-3 : ℝ) := by
        rw [Real.rpow_neg hnz.le, Real.rpow_neg (half_pos hx₀).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hx₀) 3)
          (Real.rpow_le_rpow (half_pos hx₀).le (hsep y hy t hts) (by norm_num))
      have htot := (abs_sub _ _).trans (add_le_add ha hb)
      linarith
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t ht => ?_
      have hts : t ∈ Icc (-(d / 2)) (d / 2) := Ioc_subset_Icc_self ht
      have hne0 : x - t • e₁ ≠ 0 := hne x hx t hts
      unfold invNormHess
      have hc_y : ContinuousAt (fun y : E3 => y - t • e₁) x :=
        continuousAt_id.sub continuousAt_const
      have hr5 : ContinuousAt (fun y : E3 => 3 * ‖y - t • e₁‖ ^ (-5 : ℝ)) x :=
        continuousAt_const.mul (ContinuousAt.rpow_const hc_y.norm (Or.inl (norm_ne_zero_iff.mpr hne0)))
      have hci : ContinuousAt (fun y : E3 => (y - t • e₁) i) x :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).continuousAt.comp hc_y
      have hcj : ContinuousAt (fun y : E3 => (y - t • e₁) j) x :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).continuousAt.comp hc_y
      have hr3 : ContinuousAt (fun y : E3 => if i = j then ‖y - t • e₁‖ ^ (-3 : ℝ) else 0) x := by
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]
          exact ContinuousAt.rpow_const hc_y.norm (Or.inl (norm_ne_zero_iff.mpr hne0))
        · simp only [hij, ↓reduceIte]; exact continuousAt_const
      exact ((hr5.mul hci).mul hcj).sub hr3
  -- Step D: Conclude ContDiffAt ℝ 1 (g i) x₀ -> ContDiffAt ℝ 1 f' x₀ -> ContDiffAt ℝ 2 (segPot d) x₀
  have hcd1_g : ∀ i : Fin 3, ContDiffAt ℝ 1 (g i) x₀ := fun i => by
    have hcont_g' : ContinuousOn (g' i) s := by
      dsimp only [g']
      simp_rw [Fin.sum_univ_three]
      exact (((hcont_h i 0).smul continuousOn_const).add
        ((hcont_h i 1).smul continuousOn_const)).add
        ((hcont_h i 2).smul continuousOn_const)
    exact contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨g' i, ⟨s, hs_nhds, hderiv2 i⟩, contDiffAt_zero.mpr ⟨s, hs_nhds, hcont_g'⟩⟩
  have hcd1_f' : ContDiffAt ℝ 1 f' x₀ :=
    ContDiffAt.sum fun i _ => (hcd1_g i).smul contDiffAt_const
  have hcd2 : ContDiffAt ℝ 2 (segPot d) x₀ :=
    contDiffAt_succ_iff_hasFDerivAt.mpr ⟨f', ⟨s, hs_nhds, hderiv1⟩, hcd1_f'⟩
  refine ⟨hcd2, ?_⟩
  -- Step E: Compute Δ (segPot d) x₀ = ∑ i, h i i x₀ = 0
  have hfderiv_eq : fderiv ℝ (segPot d) =ᶠ[𝓝 x₀] f' := by
    filter_upwards [hs_nhds] with y hy
    exact (hderiv1 y hy).fderiv
  have hterm_eq : ∀ i : Fin 3,
      iteratedFDeriv ℝ 2 (segPot d) x₀
        ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i] =
        h i i x₀ := fun i => by
    let ei : E3 := EuclideanSpace.basisFun (Fin 3) ℝ i
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hfd_apply : (fderiv ℝ (fderiv ℝ (segPot d)) x₀ ei) ei =
        fderiv ℝ (fun y : E3 => fderiv ℝ (segPot d) y ei) x₀ ei := by
      have hd_fd : DifferentiableAt ℝ (fderiv ℝ (segPot d)) x₀ :=
        (hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      rw [fderiv_clm_apply hd_fd (differentiableAt_const ei)]
      simp
    rw [hfd_apply]
    have hev_gi : (fun y : E3 => fderiv ℝ (segPot d) y ei) =ᶠ[𝓝 x₀] g i := by
      filter_upwards [hfderiv_eq] with y hy
      rw [hy]
      dsimp only [f']
      rw [Fin.sum_univ_three]
      change g 0 y * ei 0 + g 1 y * ei 1 + g 2 y * ei 2 = g i y
      fin_cases i <;> simp [ei]
    rw [hev_gi.fderiv_eq, (hderiv2 i x₀ (Metric.mem_ball_self (half_pos hx₀))).fderiv]
    dsimp only [g']
    rw [Fin.sum_univ_three]
    change h i 0 x₀ * ei 0 + h i 1 x₀ * ei 1 + h i 2 x₀ * ei 2 = h i i x₀
    fin_cases i <;> simp [ei]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (segPot d) (EuclideanSpace.basisFun (Fin 3) ℝ)]
  dsimp only
  simp_rw [hterm_eq]
  have hint_ii : ∀ i : Fin 3, IntegrableOn (fun t : ℝ => invNormHess i i (x₀ - t • e₁))
      (Ioc (-(d / 2)) (d / 2)) volume := fun i =>
    ((hcont_hess i i x₀ (Metric.mem_ball_self (half_pos hx₀))).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hh_ioc : ∀ i : Fin 3, h i i x₀ =
      ∫ t in Ioc (-(d / 2)) (d / 2), invNormHess i i (x₀ - t • e₁) := fun i =>
    intervalIntegral.integral_of_le (by linarith)
  simp_rw [hh_ioc, Fin.sum_univ_three]
  have ha1 := integral_add (hint_ii 0) (hint_ii 1)
  have ha2 := integral_add ((hint_ii 0).add (hint_ii 1)) (hint_ii 2)
  dsimp only [Pi.add_apply] at ha1 ha2
  rw [← ha1, ← ha2]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  let y : E3 := x₀ - t • e₁
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr (hne x₀ (Metric.mem_ball_self (half_pos hx₀)) t
    (Ioc_subset_Icc_self ht))
  have hsum_sq : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 = ‖y‖ ^ (2 : ℝ) := by
    rw [Real.rpow_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hpow : ‖y‖ ^ (-5 : ℝ) * ‖y‖ ^ (2 : ℝ) = ‖y‖ ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hny]; norm_num
  change (3 * ‖y‖ ^ (-5 : ℝ) * y 0 * y 0 - ‖y‖ ^ (-3 : ℝ)) +
      (3 * ‖y‖ ^ (-5 : ℝ) * y 1 * y 1 - ‖y‖ ^ (-3 : ℝ)) +
      (3 * ‖y‖ ^ (-5 : ℝ) * y 2 * y 2 - ‖y‖ ^ (-3 : ℝ)) = 0
  calc (3 * ‖y‖ ^ (-5 : ℝ) * y 0 * y 0 - ‖y‖ ^ (-3 : ℝ)) +
        (3 * ‖y‖ ^ (-5 : ℝ) * y 1 * y 1 - ‖y‖ ^ (-3 : ℝ)) +
        (3 * ‖y‖ ^ (-5 : ℝ) * y 2 * y 2 - ‖y‖ ^ (-3 : ℝ))
      = 3 * (‖y‖ ^ (-5 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2)) - 3 * ‖y‖ ^ (-3 : ℝ) := by ring
    _ = 3 * (‖y‖ ^ (-5 : ℝ) * ‖y‖ ^ (2 : ℝ)) - 3 * ‖y‖ ^ (-3 : ℝ) := by rw [hsum_sq]
    _ = 0 := by rw [hpow]; ring

/-- Lower bound `segPot d x ≥ Real.log (d / (4 * η))` on `{x | distS₀ d x = 2 * η}`. -/
private lemma segPot_ge_log_on_bdry {d η : ℝ} (hd : 0 < d) (hη : 0 < η)
    {x : E3} (hx : distS₀ d x = 2 * η) :
    Real.log (d / (4 * η)) ≤ segPot d x := by
  let t₀ : ℝ := tProj d x
  have ht₀ : t₀ ∈ Icc (-(d / 2)) (d / 2) := tProj_mem_Icc hd x
  have hdist0 : ‖x - t₀ • e₁‖ = 2 * η := hx
  have htri_bound : ∀ t : ℝ, ‖x - t • e₁‖ ≤ 2 * η + |t - t₀| := fun t => by
    calc ‖x - t • e₁‖ = ‖(x - t₀ • e₁) + ((t₀ - t) • e₁)‖ := by rw [sub_smul]; abel_nf
      _ ≤ ‖x - t₀ • e₁‖ + ‖(t₀ - t) • e₁‖ := norm_add_le _ _
      _ = 2 * η + |t - t₀| := by
          rw [hdist0, norm_smul, Real.norm_eq_abs, norm_e₁, mul_one, abs_sub_comm]
  have hcont_seg : ContinuousOn (fun t : ℝ => ‖x - t • e₁‖⁻¹) (Icc (-(d / 2)) (d / 2)) :=
    ContinuousOn.inv₀
      ((continuous_const.sub (continuous_id.smul continuous_const)).norm.continuousOn)
      fun t ht => norm_ne_zero_iff.mpr fun h0 => by
        have hle := distS₀_le_norm_sub hd x ht
        rw [h0, norm_zero, hx] at hle; linarith
  have hint_full : IntervalIntegrable (fun t : ℝ => ‖x - t • e₁‖⁻¹) volume (-(d / 2)) (d / 2) :=
    hcont_seg.intervalIntegrable_of_Icc (by linarith)
  have hlog_eval : ∫ s in (0 : ℝ)..(d / 2), (2 * η + s)⁻¹ = Real.log (1 + d / (4 * η)) := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) (d / 2),
        HasDerivAt (fun r : ℝ => Real.log (2 * η + r)) (2 * η + s)⁻¹ s := by
      intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      have hpos : 0 < 2 * η + s := by linarith [hs.1]
      have hlin : HasDerivAt (fun r : ℝ => 2 * η + r) 1 s := by
        simpa using (hasDerivAt_id s).const_add (2 * η)
      simpa using hlin.log hpos.ne'
    have hcont_inv : ContinuousOn (fun s : ℝ => (2 * η + s)⁻¹) (Icc (0 : ℝ) (d / 2)) :=
      ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn
        fun s hs => by linarith [hs.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_inv.intervalIntegrable_of_Icc (by linarith)), add_zero,
      ← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp; ring
  have hlog_le : Real.log (d / (4 * η)) ≤ Real.log (1 + d / (4 * η)) :=
    Real.log_le_log (by positivity) (by linarith)
  refine hlog_le.trans ?_
  rw [← hlog_eval]
  unfold segPot
  rcases le_total t₀ 0 with ht₀_neg | ht₀_pos
  · -- Subinterval [t₀, t₀ + d/2] ⊆ [-d/2, d/2]
    have hsub : Ioc t₀ (t₀ + d / 2) ⊆ Ioc (-(d / 2)) (d / 2) :=
      Ioc_subset_Ioc ht₀.1 (by linarith)
    have h1 : (∫ s in (0 : ℝ)..(d / 2), (2 * η + s)⁻¹) =
        ∫ t in t₀..(t₀ + d / 2), (2 * η + (t - t₀))⁻¹ := by
      have hcomp := intervalIntegral.integral_comp_sub_right (fun s : ℝ => (2 * η + s)⁻¹) t₀
        (a := t₀) (b := t₀ + d / 2)
      simpa using hcomp.symm
    rw [h1, intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    have hmono1 : ∫ t in Ioc t₀ (t₀ + d / 2), (2 * η + (t - t₀))⁻¹ ≤
        ∫ t in Ioc t₀ (t₀ + d / 2), ‖x - t • e₁‖⁻¹ := by
      have hint_l : IntegrableOn (fun t : ℝ => (2 * η + (t - t₀))⁻¹) (Ioc t₀ (t₀ + d / 2)) volume := by
        refine (ContinuousOn.inv₀
          (f := fun t : ℝ => 2 * η + (t - t₀))
          (continuous_const.add (continuous_id.sub continuous_const)).continuousOn
          fun t ht => by show 2 * η + (t - t₀) ≠ 0; linarith [ht.1]).integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
      have hint_r : IntegrableOn (fun t : ℝ => ‖x - t • e₁‖⁻¹) (Ioc t₀ (t₀ + d / 2)) volume :=
        (hcont_seg.integrableOn_compact isCompact_Icc).mono_set
          (hsub.trans Ioc_subset_Icc_self)
      refine setIntegral_mono_on hint_l hint_r measurableSet_Ioc fun t ht => ?_
      have hpos_n : 0 < ‖x - t • e₁‖ := by
        have := distS₀_le_norm_sub hd x (Ioc_subset_Icc_self (hsub ht))
        linarith
      refine inv_anti₀ hpos_n ?_
      have := htri_bound t
      rwa [abs_of_nonneg (by linarith [ht.1])] at this
    have hmono2 : ∫ t in Ioc t₀ (t₀ + d / 2), ‖x - t • e₁‖⁻¹ ≤
        ∫ t in Ioc (-(d / 2)) (d / 2), ‖x - t • e₁‖⁻¹ :=
      setIntegral_mono_set
        ((hcont_seg.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => inv_nonneg.mpr (norm_nonneg _))
        (Eventually.of_forall hsub)
    exact hmono1.trans hmono2
  · -- Subinterval [t₀ - d/2, t₀] ⊆ [-d/2, d/2]
    have hsub : Ioc (t₀ - d / 2) t₀ ⊆ Ioc (-(d / 2)) (d / 2) :=
      Ioc_subset_Ioc (by linarith) ht₀.2
    have h1 : (∫ s in (0 : ℝ)..(d / 2), (2 * η + s)⁻¹) =
        ∫ t in (t₀ - d / 2)..t₀, (2 * η + (t₀ - t))⁻¹ := by
      have hcomp := intervalIntegral.integral_comp_sub_left (fun s : ℝ => (2 * η + s)⁻¹) t₀
        (a := t₀ - d / 2) (b := t₀)
      simpa using hcomp.symm
    rw [h1, intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    have hmono1 : ∫ t in Ioc (t₀ - d / 2) t₀, (2 * η + (t₀ - t))⁻¹ ≤
        ∫ t in Ioc (t₀ - d / 2) t₀, ‖x - t • e₁‖⁻¹ := by
      have hint_l : IntegrableOn (fun t : ℝ => (2 * η + (t₀ - t))⁻¹) (Ioc (t₀ - d / 2) t₀) volume := by
        refine (ContinuousOn.inv₀
          (f := fun t : ℝ => 2 * η + (t₀ - t))
          (continuous_const.add (continuous_const.sub continuous_id)).continuousOn
          fun t ht => by show 2 * η + (t₀ - t) ≠ 0; linarith [ht.2]).integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
      have hint_r : IntegrableOn (fun t : ℝ => ‖x - t • e₁‖⁻¹) (Ioc (t₀ - d / 2) t₀) volume :=
        (hcont_seg.integrableOn_compact isCompact_Icc).mono_set
          (hsub.trans Ioc_subset_Icc_self)
      refine setIntegral_mono_on hint_l hint_r measurableSet_Ioc fun t ht => ?_
      have hpos_n : 0 < ‖x - t • e₁‖ := by
        have := distS₀_le_norm_sub hd x (Ioc_subset_Icc_self (hsub ht))
        linarith
      refine inv_anti₀ hpos_n ?_
      have := htri_bound t
      rwa [abs_of_nonpos (by linarith [ht.2]), neg_sub] at this
    have hmono2 : ∫ t in Ioc (t₀ - d / 2) t₀, ‖x - t • e₁‖⁻¹ ≤
        ∫ t in Ioc (-(d / 2)) (d / 2), ‖x - t • e₁‖⁻¹ :=
      setIntegral_mono_set
        ((hcont_seg.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => inv_nonneg.mpr (norm_nonneg _))
        (Eventually.of_forall hsub)
    exact hmono1.trans hmono2

/-- Absolute upper bound `segPot d x ≤ 16 / 7` on `Metric.ball ((d / 2) • e₂) (d / 16)`. -/
private lemma segPot_le_on_test_ball {d : ℝ} (hd : 0 < d) {x : E3}
    (hx : x ∈ Metric.ball ((d / 2) • e₂) (d / 16)) :
    segPot d x ≤ 16 / 7 := by
  have hx1 : 7 * d / 16 ≤ x 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hcoord : |(x - (d / 2) • e₂) 1| ≤ ‖x - (d / 2) • e₂‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - (d / 2) • e₂) 1
    have hval : (x - (d / 2) • e₂) 1 = x 1 - d / 2 := by
      simp [e₂_apply_one]
    rw [hval] at hcoord
    linarith [(abs_le.mp (hcoord.trans hx.le)).1]
  have hnorm_ge : ∀ t : ℝ, 7 * d / 16 ≤ ‖x - t • e₁‖ := fun t => by
    have hcoord : |(x - t • e₁) 1| ≤ ‖x - t • e₁‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - t • e₁) 1
    have hval : (x - t • e₁) 1 = x 1 := by simp [e₁_apply_one]
    rw [hval] at hcoord
    exact hx1.trans ((le_abs_self (x 1)).trans hcoord)
  have hcont_seg : ContinuousOn (fun t : ℝ => ‖x - t • e₁‖⁻¹) (Icc (-(d / 2)) (d / 2)) :=
    ContinuousOn.inv₀
      ((continuous_const.sub (continuous_id.smul continuous_const)).norm.continuousOn)
      fun t _ => by have := hnorm_ge t; linarith
  unfold segPot
  calc ∫ t in (-(d / 2))..(d / 2), ‖x - t • e₁‖⁻¹
      ≤ ∫ _ in (-(d / 2))..(d / 2), (16 / (7 * d) : ℝ) :=
        intervalIntegral.integral_mono_on (by linarith)
          (hcont_seg.intervalIntegrable_of_Icc (by linarith)) intervalIntegrable_const
          fun t _ => by
            have h1 : ‖x - t • e₁‖⁻¹ ≤ (7 * d / 16)⁻¹ := inv_anti₀ (by positivity) (hnorm_ge t)
            linarith [show (7 * d / 16)⁻¹ = 16 / (7 * d) by field_simp]
    _ = 16 / 7 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp; ring

private lemma laplacian_sub_mul_eq_zero {f g : E3 → ℝ} {c : ℝ} {y : E3}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y)
    (hlf : Δ f y = 0) (hlg : Δ g y = 0) :
    ContDiffAt ℝ 2 (fun z => f z - c * g z) y ∧ Δ (fun z => f z - c * g z) y = 0 := by
  have heq : (fun z : E3 => f z - c * g z) = f + ((-c) • g) := by
    ext z; simp [sub_eq_add_neg]
  rw [heq]
  have hsm : ContDiffAt ℝ 2 ((-c) • g) y := hg.const_smul (-c)
  refine ⟨hf.add hsm, ?_⟩
  rw [hf.laplacian_add hsm, laplacian_smul (-c) hg, hlf, hlg, smul_zero, add_zero]

/-! ### 7. Main theorem: Lemma 3 (Exclusion of a local Coulomb limit) -/

/-- Step 4 helper: construct the `L²`-Riesz density `u` of `Λ(q) = (-1/2) cum₄(q, q₂, q₃, q₄)`
on `ball 0 (1/3)` with `0 ≤ u ≤ 16 a₁² / d²` on `ball 0 (1/3)` and `u ≤ 40 a₁² / d` on
`{1/5 < ‖x‖ < 1/3}`. -/
private lemma lemma_3_density_on_ball
    {ν₁ : FieldLaw} {k₁ : ℝ → ℝ} {a₁ d η : ℝ}
    (ha₁ : 0 < a₁) (hd : 0 < d) (hd_small : d < 1 / 100) (hη : 0 < η) (hη_small : η < d / 32)
    (hmean₁ : ∀ f : RealTest, fieldMean ν₁ f = 0)
    (hpow₁ : ∀ f : RealTest, HasCompactSupport (f : E3 → ℝ) → ∀ p : ℕ,
      Integrable (fun ξ : TemperedField => (ξ f) ^ (2 * p)) ν₁.toMeasure)
    (hrep₁ : RepresentsCovDensity ν₁ (fun x => k₁ ‖x‖))
    (hae₁ : ∀ᵐ z : E3 ∂(volume.restrict (Metric.ball (0 : E3) 1)), k₁ ‖z‖ = a₁ / ‖z‖)
    (hpaired₁ : ∀ q₁ q₂ q₃ q₄ : RealTest,
      (∀ x, 0 ≤ q₁ x) → (∀ x, 0 ≤ q₂ x) → (∀ x, 0 ≤ q₃ x) → (∀ x, 0 ≤ q₄ x) →
      let D := (-1 / 2 : ℝ) * fieldFourthCumulant ν₁ q₁ q₂ q₃ q₄
      0 ≤ D ∧ D ≤ fieldCov ν₁ q₁ q₂ * fieldCov ν₁ q₃ q₄ ∧
        D ≤ fieldCov ν₁ q₁ q₃ * fieldCov ν₁ q₂ q₄ ∧
        D ≤ fieldCov ν₁ q₁ q₄ * fieldCov ν₁ q₂ q₃) :
    let q₂ := shiftedProfile (-(d / 2) • e₁) η hη
    let q₃ := shiftedProfile (0 : E3) η hη
    let q₄ := shiftedProfile ((d / 2) • e₁) η hη
    ∃ u : E3 → ℝ,
      IntegrableOn u (Metric.ball (0 : E3) (1 / 3)) volume ∧
      (∀ q : RealTest, tsupport (q : E3 → ℝ) ⊆ Metric.ball (0 : E3) (1 / 3) →
        (-1 / 2 : ℝ) * fieldFourthCumulant ν₁ q q₂ q₃ q₄ =
          ∫ x in Metric.ball (0 : E3) (1 / 3), u x * q x) ∧
      (∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) (1 / 3))), 0 ≤ u x ∧ u x ≤ 16 * a₁ ^ 2 / d ^ 2) ∧
      (∀ᵐ x ∂(volume.restrict {x : E3 | 1 / 5 < ‖x‖ ∧ ‖x‖ < 1 / 3}), u x ≤ 40 * a₁ ^ 2 / d) := by
  let C₂ : ℝ := 16 * a₁ ^ 2
  let C₂' : ℝ := 40 * a₁ ^ 2
  have hC₂ : 0 < C₂ := by positivity
  have hC₂' : 0 < C₂' := by positivity
  let p₂ : E3 := -(d / 2) • e₁
  let p₃ : E3 := (0 : E3)
  let p₄ : E3 := (d / 2) • e₁
  let q₂ : RealTest := shiftedProfile p₂ η hη
  let q₃ : RealTest := shiftedProfile p₃ η hη
  let q₄ : RealTest := shiftedProfile p₄ η hη
  have hq₂ : IsProfile q₂ := shiftedProfile_isProfile p₂ η hη
  have hq₃ : IsProfile q₃ := shiftedProfile_isProfile p₃ η hη
  have hq₄ : IsProfile q₄ := shiftedProfile_isProfile p₄ η hη
  have hts₂ : tsupport (q₂ : E3 → ℝ) ⊆ Metric.ball p₂ η := shiftedProfile_tsupport_subset p₂ η hη
  have hts₃ : tsupport (q₃ : E3 → ℝ) ⊆ Metric.ball p₃ η := shiftedProfile_tsupport_subset p₃ η hη
  have hts₄ : tsupport (q₄ : E3 → ℝ) ⊆ Metric.ball p₄ η := shiftedProfile_tsupport_subset p₄ η hη
  have hp₂_norm : ‖p₂‖ = d / 2 := by
    dsimp [p₂]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hd), norm_e₁, mul_one]
  have hp₄_norm : ‖p₄‖ = d / 2 := by
    dsimp [p₄]; rw [norm_smul, Real.norm_of_nonneg (half_pos hd).le, norm_e₁, mul_one]
  let Λ : RealTest → ℝ := fun q => (-1 / 2 : ℝ) * fieldFourthCumulant ν₁ q q₂ q₃ q₄
  have hΛ_add : ∀ f₁ f₂ : RealTest, HasCompactSupport (f₁ : E3 → ℝ) → HasCompactSupport (f₂ : E3 → ℝ) →
      Λ (f₁ + f₂) = Λ f₁ + Λ f₂ := by
    intro f₁ f₂ hf₁ hf₂
    dsimp only [Λ]
    unfold fieldFourthCumulant fieldCov
    simp only [hmean₁, sub_zero, map_add]
    have h4_1 := integrable_mul4_of_even_pow hpow₁ hf₁ hq₂.1 hq₃.1 hq₄.1
    have h4_2 := integrable_mul4_of_even_pow hpow₁ hf₂ hq₂.1 hq₃.1 hq₄.1
    have h2 : ∀ f g : RealTest, HasCompactSupport (f : E3 → ℝ) → HasCompactSupport (g : E3 → ℝ) →
        Integrable (fun ξ : TemperedField => ξ f * ξ g) ν₁.toMeasure := fun f g hf hg => by
      have h1 := (hpow₁ f hf 1).add (hpow₁ g hg 1)
      refine h1.mono' ((continuous_eval_field f).mul (continuous_eval_field g)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      change ‖ξ f * ξ g‖ ≤ (ξ f) ^ 2 + (ξ g) ^ 2
      rw [Real.norm_eq_abs, abs_mul]
      have := sq_nonneg (|ξ f| - |ξ g|); nlinarith [sq_abs (ξ f), sq_abs (ξ g)]
    have hexp4 : (fun ξ : TemperedField => (ξ f₁ + ξ f₂) * ξ q₂ * ξ q₃ * ξ q₄) =
        fun ξ => ξ f₁ * ξ q₂ * ξ q₃ * ξ q₄ + ξ f₂ * ξ q₂ * ξ q₃ * ξ q₄ := by ext ξ; ring
    have hexp2 : ∀ g : RealTest, (fun ξ : TemperedField => (ξ f₁ + ξ f₂) * ξ g) =
        fun ξ => ξ f₁ * ξ g + ξ f₂ * ξ g := fun g => by ext ξ; ring
    rw [hexp4, integral_add h4_1 h4_2, hexp2 q₂, integral_add (h2 f₁ q₂ hf₁ hq₂.1) (h2 f₂ q₂ hf₂ hq₂.1),
      hexp2 q₃, integral_add (h2 f₁ q₃ hf₁ hq₃.1) (h2 f₂ q₃ hf₂ hq₃.1),
      hexp2 q₄, integral_add (h2 f₁ q₄ hf₁ hq₄.1) (h2 f₂ q₄ hf₂ hq₄.1)]
    ring
  have hΛ_smul : ∀ (c : ℝ) (f : RealTest), HasCompactSupport (f : E3 → ℝ) →
      Λ (c • f) = c * Λ f := by
    intro c f _
    dsimp only [Λ]
    unfold fieldFourthCumulant fieldCov
    simp only [hmean₁, sub_zero, map_smul, smul_eq_mul]
    have h4 : (fun ξ : TemperedField => c * ξ f * ξ q₂ * ξ q₃ * ξ q₄) =
        fun ξ => c * (ξ f * ξ q₂ * ξ q₃ * ξ q₄) := by ext ξ; ring
    have h2 : ∀ g : RealTest, (fun ξ : TemperedField => c * ξ f * ξ g) =
        fun ξ => c * (ξ f * ξ g) := fun g => by ext ξ; ring
    rw [h4, integral_const_mul, h2 q₂, integral_const_mul, h2 q₃, integral_const_mul,
      h2 q₄, integral_const_mul]
    ring
  -- Step 4: Upper bounds on Λ on B = ball 0 (1/3) and A = {1/5 < ‖x‖ < 1/3}, then Riesz density u
  let B : Set E3 := Metric.ball (0 : E3) (1 / 3)
  let A : Set E3 := {x : E3 | 1 / 5 < ‖x‖ ∧ ‖x‖ < 1 / 3}
  have hcov_34 : fieldCov ν₁ q₃ q₄ ≤ 4 * a₁ / d := by
    have h := fieldCov_le_of_dist_bounds ha₁ (show (0 : ℝ) < d / 4 by positivity) hrep₁ hae₁
      hq₃.2.1 hq₄.2.1 fun x hx y hy => by
        have hx' := Metric.mem_ball.mp (hts₃ hx)
        have hy' := Metric.mem_ball.mp (hts₄ hy)
        rw [dist_eq_norm] at hx' hy'
        dsimp only [p₃] at hx'
        rw [sub_zero] at hx'
        constructor
        · have htri : ‖p₄‖ ≤ ‖x‖ + ‖x - y‖ + ‖y - p₄‖ := by
            calc ‖p₄‖ = ‖x - (x - y) - (y - p₄)‖ := by abel_nf
              _ ≤ ‖x - (x - y)‖ + ‖y - p₄‖ := norm_sub_le _ _
              _ ≤ ‖x‖ + ‖x - y‖ + ‖y - p₄‖ := by linarith [norm_sub_le x (x - y)]
          rw [hp₄_norm] at htri; linarith
        · calc ‖x - y‖ = ‖x - (y - p₄) - p₄‖ := by abel_nf
            _ ≤ ‖x - (y - p₄)‖ + ‖p₄‖ := norm_sub_le _ _
            _ ≤ ‖x‖ + ‖y - p₄‖ + ‖p₄‖ := by linarith [norm_sub_le x (y - p₄)]
            _ < 1 := by rw [hp₄_norm]; linarith
    rw [hq₃.2.2, hq₄.2.2, mul_one, mul_one] at h
    linarith [show a₁ / (d / 4) = 4 * a₁ / d by field_simp]
  have hcov_23 : fieldCov ν₁ q₂ q₃ ≤ 4 * a₁ / d := by
    have h := fieldCov_le_of_dist_bounds ha₁ (show (0 : ℝ) < d / 4 by positivity) hrep₁ hae₁
      hq₂.2.1 hq₃.2.1 fun x hx y hy => by
        have hx' := Metric.mem_ball.mp (hts₂ hx)
        have hy' := Metric.mem_ball.mp (hts₃ hy)
        rw [dist_eq_norm] at hx' hy'
        dsimp only [p₃] at hy'
        rw [sub_zero] at hy'
        constructor
        · have htri : ‖p₂‖ ≤ ‖x - p₂‖ + ‖x - y‖ + ‖y‖ := by
            have h1 : ‖p₂‖ ≤ ‖(x - y) - (x - p₂)‖ + ‖y‖ := by
              calc ‖p₂‖ = ‖(x - y) - (x - p₂) + y‖ := by abel_nf
                _ ≤ ‖(x - y) - (x - p₂)‖ + ‖y‖ := norm_add_le _ _
            linarith [norm_sub_le (x - y) (x - p₂)]
          rw [hp₂_norm] at htri; linarith
        · calc ‖x - y‖ = ‖(x - p₂) + p₂ - y‖ := by abel_nf
            _ ≤ ‖(x - p₂) + p₂‖ + ‖y‖ := norm_sub_le _ _
            _ ≤ ‖x - p₂‖ + ‖p₂‖ + ‖y‖ := by linarith [norm_add_le (x - p₂) p₂]
            _ < 1 := by rw [hp₂_norm]; linarith
    rw [hq₂.2.2, hq₃.2.2, mul_one, mul_one] at h
    linarith [show a₁ / (d / 4) = 4 * a₁ / d by field_simp]
  -- Smooth σ-split upper bound on B: Λ q ≤ (C₂ / d²) * ∫ q
  have hΛ_upper : ∀ q : RealTest, (∀ x, 0 ≤ q x) → tsupport (q : E3 → ℝ) ⊆ B →
      Λ q ≤ (C₂ / d ^ 2) * ∫ x : E3, q x := by
    intro q hq_nn hq_sub
    have hq_cs : HasCompactSupport (q : E3 → ℝ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (1 / 3))
        ((subset_tsupport _).trans (hq_sub.trans Metric.ball_subset_closedBall))
    let σ : E3 → ℝ := fun x => Real.smoothTransition (1 / 2 + 4 * x 0 / d)
    have hσ_diff : ContDiff ℝ ∞ σ := by
      unfold σ
      refine Real.smoothTransition.contDiff.comp ?_
      have hc0 : ContDiff ℝ ∞ (fun x : E3 => x 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
      exact contDiff_const.add ((contDiff_const.mul hc0).div_const d)
    have hσ_01 : ∀ x : E3, 0 ≤ σ x ∧ σ x ≤ 1 := fun x =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    let qR : RealTest := ofSmoothCompact (hσ_diff.mul (q.smooth (⊤ : ℕ∞))) hq_cs.mul_left
    let qL : RealTest := ofSmoothCompact (((contDiff_const (c := (1 : ℝ))).sub hσ_diff).mul (q.smooth (⊤ : ℕ∞))) hq_cs.mul_left
    have hq_split : q = qR + qL := by
      ext x
      change q x = σ x * q x + (1 - σ x) * q x
      ring
    have hqR_nn : ∀ x, 0 ≤ qR x := fun x => mul_nonneg (hσ_01 x).1 (hq_nn x)
    have hqL_nn : ∀ x, 0 ≤ qL x := fun x => mul_nonneg (by linarith [(hσ_01 x).2]) (hq_nn x)
    have hqR_sub : tsupport (qR : E3 → ℝ) ⊆ tsupport (q : E3 → ℝ) :=
      closure_mono fun x hx => by
        rw [Function.mem_support] at hx ⊢
        intro h0; exact hx (by change σ x * q x = 0; rw [h0, mul_zero])
    have hqL_sub : tsupport (qL : E3 → ℝ) ⊆ tsupport (q : E3 → ℝ) :=
      closure_mono fun x hx => by
        rw [Function.mem_support] at hx ⊢
        intro h0; exact hx (by change (1 - σ x) * q x = 0; rw [h0, mul_zero])
    have hqR_x0 : ∀ x ∈ tsupport (qR : E3 → ℝ), -(d / 8) ≤ x 0 := by
      have hclosed : IsClosed {x : E3 | -(d / 8) ≤ x 0} :=
        isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)
      refine closure_minimal (fun x hx => ?_) hclosed
      rw [Function.mem_support] at hx
      show -(d / 8) ≤ x 0
      by_contra hlt; push Not at hlt
      have harg : 1 / 2 + 4 * x 0 / d ≤ 0 := by
        have h1 : 4 * x 0 / d < -(1 / 2 : ℝ) := by rw [div_lt_iff₀ hd]; linarith
        linarith
      have hσ0 : σ x = 0 := Real.smoothTransition.zero_of_nonpos harg
      exact hx (by change σ x * q x = 0; rw [hσ0, zero_mul])
    have hqL_x0 : ∀ x ∈ tsupport (qL : E3 → ℝ), x 0 ≤ d / 8 := by
      have hclosed : IsClosed {x : E3 | x 0 ≤ d / 8} :=
        isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0) continuous_const
      refine closure_minimal (fun x hx => ?_) hclosed
      rw [Function.mem_support] at hx
      show x 0 ≤ d / 8
      by_contra hgt; push Not at hgt
      have harg : 1 ≤ 1 / 2 + 4 * x 0 / d := by
        have h1 : (1 / 2 : ℝ) < 4 * x 0 / d := by rw [lt_div_iff₀ hd]; linarith
        linarith
      have hσ1 : σ x = 1 := Real.smoothTransition.one_of_one_le harg
      exact hx (by change (1 - σ x) * q x = 0; rw [hσ1, sub_self, zero_mul])
    have hcov_qR : fieldCov ν₁ qR q₂ ≤ (4 * a₁ / d) * ∫ x : E3, qR x := by
      have h := fieldCov_le_of_dist_bounds ha₁ (show (0 : ℝ) < d / 4 by positivity) hrep₁ hae₁
        hqR_nn hq₂.2.1 fun x hx y hy => by
          have hxB : ‖x‖ < 1 / 3 := by
            simpa [B, Metric.mem_ball, dist_zero_right] using hq_sub (hqR_sub hx)
          have hyB := Metric.mem_ball.mp (hts₂ hy)
          rw [dist_eq_norm] at hyB
          have hx0 := hqR_x0 x hx
          constructor
          · have hxp₂ : 3 * d / 8 ≤ ‖x - p₂‖ := by
              have hcoord : |(x - p₂) 0| ≤ ‖x - p₂‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p₂) 0
              have hval : (x - p₂) 0 = x 0 + d / 2 := by
                simp [p₂, e₁_apply_zero]
              rw [hval] at hcoord
              exact (by linarith : 3 * d / 8 ≤ x 0 + d / 2).trans ((le_abs_self _).trans hcoord)
            have htri : ‖x - p₂‖ ≤ ‖x - y‖ + ‖y - p₂‖ := by
              calc ‖x - p₂‖ = ‖(x - y) + (y - p₂)‖ := by abel_nf
                _ ≤ ‖x - y‖ + ‖y - p₂‖ := norm_add_le _ _
            linarith
          · calc ‖x - y‖ = ‖x - (y - p₂) - p₂‖ := by abel_nf
              _ ≤ ‖x - (y - p₂)‖ + ‖p₂‖ := norm_sub_le _ _
              _ ≤ ‖x‖ + ‖y - p₂‖ + ‖p₂‖ := by linarith [norm_sub_le x (y - p₂)]
              _ < 1 := by rw [hp₂_norm]; linarith
      rw [hq₂.2.2, mul_one] at h
      linarith [show a₁ / (d / 4) * ∫ x : E3, qR x = 4 * a₁ / d * ∫ x : E3, qR x by field_simp]
    have hcov_qL : fieldCov ν₁ qL q₄ ≤ (4 * a₁ / d) * ∫ x : E3, qL x := by
      have h := fieldCov_le_of_dist_bounds ha₁ (show (0 : ℝ) < d / 4 by positivity) hrep₁ hae₁
        hqL_nn hq₄.2.1 fun x hx y hy => by
          have hxB : ‖x‖ < 1 / 3 := by
            simpa [B, Metric.mem_ball, dist_zero_right] using hq_sub (hqL_sub hx)
          have hyB := Metric.mem_ball.mp (hts₄ hy)
          rw [dist_eq_norm] at hyB
          have hx0 := hqL_x0 x hx
          constructor
          · have hxp₄ : 3 * d / 8 ≤ ‖x - p₄‖ := by
              have hcoord : |(x - p₄) 0| ≤ ‖x - p₄‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p₄) 0
              have hval : (x - p₄) 0 = x 0 - d / 2 := by
                simp [p₄, e₁_apply_zero]
              rw [hval] at hcoord
              exact (by linarith : 3 * d / 8 ≤ -(x 0 - d / 2)).trans ((neg_le_abs _).trans hcoord)
            have htri : ‖x - p₄‖ ≤ ‖x - y‖ + ‖y - p₄‖ := by
              calc ‖x - p₄‖ = ‖(x - y) + (y - p₄)‖ := by abel_nf
                _ ≤ ‖x - y‖ + ‖y - p₄‖ := norm_add_le _ _
            linarith
          · calc ‖x - y‖ = ‖x - (y - p₄) - p₄‖ := by abel_nf
              _ ≤ ‖x - (y - p₄)‖ + ‖p₄‖ := norm_sub_le _ _
              _ ≤ ‖x‖ + ‖y - p₄‖ + ‖p₄‖ := by linarith [norm_sub_le x (y - p₄)]
              _ < 1 := by rw [hp₄_norm]; linarith
      rw [hq₄.2.2, mul_one] at h
      linarith [show a₁ / (d / 4) * ∫ x : E3, qL x = 4 * a₁ / d * ∫ x : E3, qL x by field_simp]
    have hΛ_R : Λ qR ≤ (C₂ / d ^ 2) * ∫ x : E3, qR x := by
      have hp := (hpaired₁ qR q₂ q₃ q₄ hqR_nn hq₂.2.1 hq₃.2.1 hq₄.2.1).2.1
      have h34_nn : 0 ≤ fieldCov ν₁ q₃ q₄ := by
        rw [fieldCov_eq_inv_norm_of_dist_lt_one hrep₁ hae₁ fun x hx y hy => by
          have hx' := Metric.mem_ball.mp (hts₃ hx); have hy' := Metric.mem_ball.mp (hts₄ hy)
          rw [dist_eq_norm] at hx' hy'; dsimp only [p₃] at hx'; rw [sub_zero] at hx'
          calc ‖x - y‖ = ‖x - (y - p₄) - p₄‖ := by abel_nf
            _ ≤ ‖x - (y - p₄)‖ + ‖p₄‖ := norm_sub_le _ _
            _ ≤ ‖x‖ + ‖y - p₄‖ + ‖p₄‖ := by linarith [norm_sub_le x (y - p₄)]
            _ < 1 := by rw [hp₄_norm]; linarith]
        exact integral_nonneg fun x => integral_nonneg fun y =>
          mul_nonneg (mul_nonneg (hq₃.2.1 x) (hq₄.2.1 y)) (div_nonneg ha₁.le (norm_nonneg _))
      have hprod := mul_le_mul hcov_qR hcov_34 h34_nn
        (mul_nonneg (by positivity) (integral_nonneg hqR_nn))
      calc Λ qR ≤ fieldCov ν₁ qR q₂ * fieldCov ν₁ q₃ q₄ := hp
        _ ≤ (4 * a₁ / d * ∫ x : E3, qR x) * (4 * a₁ / d) := hprod
        _ = (C₂ / d ^ 2) * ∫ x : E3, qR x := by dsimp [C₂]; ring
    have hΛ_L : Λ qL ≤ (C₂ / d ^ 2) * ∫ x : E3, qL x := by
      have hp := (hpaired₁ qL q₂ q₃ q₄ hqL_nn hq₂.2.1 hq₃.2.1 hq₄.2.1).2.2.2
      have h23_nn : 0 ≤ fieldCov ν₁ q₂ q₃ := by
        rw [fieldCov_eq_inv_norm_of_dist_lt_one hrep₁ hae₁ fun x hx y hy => by
          have hx' := Metric.mem_ball.mp (hts₂ hx); have hy' := Metric.mem_ball.mp (hts₃ hy)
          rw [dist_eq_norm] at hx' hy'; dsimp only [p₃] at hy'; rw [sub_zero] at hy'
          calc ‖x - y‖ = ‖(x - p₂) + p₂ - y‖ := by abel_nf
            _ ≤ ‖(x - p₂) + p₂‖ + ‖y‖ := norm_sub_le _ _
            _ ≤ ‖x - p₂‖ + ‖p₂‖ + ‖y‖ := by linarith [norm_add_le (x - p₂) p₂]
            _ < 1 := by rw [hp₂_norm]; linarith]
        exact integral_nonneg fun x => integral_nonneg fun y =>
          mul_nonneg (mul_nonneg (hq₂.2.1 x) (hq₃.2.1 y)) (div_nonneg ha₁.le (norm_nonneg _))
      have hprod := mul_le_mul hcov_qL hcov_23 h23_nn
        (mul_nonneg (by positivity) (integral_nonneg hqL_nn))
      calc Λ qL ≤ fieldCov ν₁ qL q₄ * fieldCov ν₁ q₂ q₃ := hp
        _ ≤ (4 * a₁ / d * ∫ x : E3, qL x) * (4 * a₁ / d) := hprod
        _ = (C₂ / d ^ 2) * ∫ x : E3, qL x := by dsimp [C₂]; ring
    have hint_sum : ∫ x : E3, q x = (∫ x : E3, qR x) + ∫ x : E3, qL x := by
      rw [← integral_add qR.integrable qL.integrable]
      congr 1; ext x; exact congrArg (fun f : RealTest => f x) hq_split
    rw [hq_split, hΛ_add qR qL hq_cs.mul_left hq_cs.mul_left, ← hq_split, hint_sum]
    linarith
  -- Annulus upper bound on A = {1/5 < ‖x‖ < 1/3}: Λ q ≤ (C₂' / d) * ∫ q
  have hΛ_annulus : ∀ q : RealTest, (∀ x, 0 ≤ q x) → tsupport (q : E3 → ℝ) ⊆ A →
      Λ q ≤ (C₂' / d) * ∫ x : E3, q x := by
    intro q hq_nn hq_sub
    have hcov_q2 : fieldCov ν₁ q q₂ ≤ (10 * a₁) * ∫ x : E3, q x := by
      have h := fieldCov_le_of_dist_bounds ha₁ (show (0 : ℝ) < 1 / 10 by norm_num) hrep₁ hae₁
        hq_nn hq₂.2.1 fun x hx y hy => by
          have hxA := hq_sub hx
          have hyB := Metric.mem_ball.mp (hts₂ hy)
          rw [dist_eq_norm] at hyB
          have hny : ‖y‖ ≤ d / 2 + η := by
            calc ‖y‖ = ‖(y - p₂) + p₂‖ := by abel_nf
              _ ≤ ‖y - p₂‖ + ‖p₂‖ := norm_add_le _ _
              _ ≤ η + d / 2 := by rw [hp₂_norm]; linarith
              _ = d / 2 + η := by ring
          constructor
          · have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
              calc ‖x‖ = ‖(x - y) + y‖ := by abel_nf
                _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
            linarith [hxA.1]
          · calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
              _ < 1 := by linarith [hxA.2]
      rw [hq₂.2.2, mul_one] at h
      linarith [show a₁ / (1 / 10) * ∫ x : E3, q x = 10 * a₁ * ∫ x : E3, q x by ring]
    have hp := (hpaired₁ q q₂ q₃ q₄ hq_nn hq₂.2.1 hq₃.2.1 hq₄.2.1).2.1
    have h34_nn : 0 ≤ fieldCov ν₁ q₃ q₄ := by
      rw [fieldCov_eq_inv_norm_of_dist_lt_one hrep₁ hae₁ fun x hx y hy => by
        have hx' := Metric.mem_ball.mp (hts₃ hx); have hy' := Metric.mem_ball.mp (hts₄ hy)
        rw [dist_eq_norm] at hx' hy'; dsimp only [p₃] at hx'; rw [sub_zero] at hx'
        calc ‖x - y‖ = ‖x - (y - p₄) - p₄‖ := by abel_nf
          _ ≤ ‖x - (y - p₄)‖ + ‖p₄‖ := norm_sub_le _ _
          _ ≤ ‖x‖ + ‖y - p₄‖ + ‖p₄‖ := by linarith [norm_sub_le x (y - p₄)]
          _ < 1 := by rw [hp₄_norm]; linarith]
      exact integral_nonneg fun x => integral_nonneg fun y =>
        mul_nonneg (mul_nonneg (hq₃.2.1 x) (hq₄.2.1 y)) (div_nonneg ha₁.le (norm_nonneg _))
    have hprod := mul_le_mul hcov_q2 hcov_34 h34_nn
      (mul_nonneg (by positivity) (integral_nonneg hq_nn))
    calc Λ q ≤ fieldCov ν₁ q q₂ * fieldCov ν₁ q₃ q₄ := hp
      _ ≤ (10 * a₁ * ∫ x : E3, q x) * (4 * a₁ / d) := hprod
      _ = (C₂' / d) * ∫ x : E3, q x := by dsimp [C₂']; ring
  exact exists_density_on_ball Λ hΛ_add hΛ_smul
    (show 0 < C₂ / d ^ 2 by positivity) (show 0 < C₂' / d by positivity)
    (fun q hq_nn _ => (hpaired₁ q q₂ q₃ q₄ hq_nn hq₂.2.1 hq₃.2.1 hq₄.2.1).1)
    hΛ_upper hΛ_annulus

/-- Step 5 helper: local distributional harmonicity of `u` on `Ω = {‖x‖ < 1/3 ∧ η < distS₀ d x}`
via reflection positivity and Coulomb harmonicity. -/
private lemma lemma_3_weak_harmonic_on_Omega
    {ν₁ : FieldLaw} {k₁ : ℝ → ℝ} {a₁ d η : ℝ}
    (hd : 0 < d) (hd_small : d < 1 / 100) (hη : 0 < η) (hη_small : η < d / 32)
    (hmean₁ : ∀ f : RealTest, fieldMean ν₁ f = 0)
    (hEucl₁ : IsEuclideanInvariant ν₁)
    (hRP₁ : IsReflectionPositive ν₁)
    (hpow₁ : ∀ f : RealTest, HasCompactSupport (f : E3 → ℝ) → ∀ p : ℕ,
      Integrable (fun ξ : TemperedField => (ξ f) ^ (2 * p)) ν₁.toMeasure)
    (hrep₁ : RepresentsCovDensity ν₁ (fun x => k₁ ‖x‖))
    (hae₁ : ∀ᵐ z : E3 ∂(volume.restrict (Metric.ball (0 : E3) 1)), k₁ ‖z‖ = a₁ / ‖z‖)
    {u : E3 → ℝ}
    (hu_rep : ∀ q : RealTest, tsupport (q : E3 → ℝ) ⊆ Metric.ball (0 : E3) (1 / 3) →
      (-1 / 2 : ℝ) * fieldFourthCumulant ν₁ q
          (shiftedProfile (-(d / 2) • e₁) η hη)
          (shiftedProfile (0 : E3) η hη)
          (shiftedProfile ((d / 2) • e₁) η hη) =
        ∫ x in Metric.ball (0 : E3) (1 / 3), u x * q x) :
    ∀ x₀ ∈ {x : E3 | ‖x‖ < 1 / 3 ∧ η < distS₀ d x},
      ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x₀ ρ ⊆ {x : E3 | ‖x‖ < 1 / 3 ∧ η < distS₀ d x} ∧
        ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Metric.ball x₀ ρ →
          ∫ y in Metric.ball x₀ ρ, u y * Δ φ y = 0 := by
  let p₂ : E3 := -(d / 2) • e₁
  let p₃ : E3 := (0 : E3)
  let p₄ : E3 := (d / 2) • e₁
  let q₂ : RealTest := shiftedProfile p₂ η hη
  let q₃ : RealTest := shiftedProfile p₃ η hη
  let q₄ : RealTest := shiftedProfile p₄ η hη
  have hq₂ : IsProfile q₂ := shiftedProfile_isProfile p₂ η hη
  have hq₃ : IsProfile q₃ := shiftedProfile_isProfile p₃ η hη
  have hq₄ : IsProfile q₄ := shiftedProfile_isProfile p₄ η hη
  have hts₂ : tsupport (q₂ : E3 → ℝ) ⊆ Metric.ball p₂ η := shiftedProfile_tsupport_subset p₂ η hη
  have hts₃ : tsupport (q₃ : E3 → ℝ) ⊆ Metric.ball p₃ η := shiftedProfile_tsupport_subset p₃ η hη
  have hts₄ : tsupport (q₄ : E3 → ℝ) ⊆ Metric.ball p₄ η := shiftedProfile_tsupport_subset p₄ η hη
  let Λ : RealTest → ℝ := fun q => (-1 / 2 : ℝ) * fieldFourthCumulant ν₁ q q₂ q₃ q₄
  let B : Set E3 := Metric.ball (0 : E3) (1 / 3)
  let Ω : Set E3 := {x : E3 | ‖x‖ < 1 / 3 ∧ η < distS₀ d x}
  have hΩ_sub : Ω ⊆ B := fun x hx => by rw [Metric.mem_ball, dist_zero_right]; exact hx.1
  intro x₀ hx₀
  · let r₀ : ℝ := distS₀ d x₀
    have hr₀ : η < r₀ := hx₀.2
    have hr₀_pos : 0 < r₀ := hη.trans hr₀
    let ρ : ℝ := min ((1 / 3 - ‖x₀‖) / 2) (min ((r₀ - η) / 4) (1 / 12))
    have hρ : 0 < ρ := lt_min (by linarith [hx₀.1]) (lt_min (by linarith) (by norm_num))
    have hρ1 : ρ ≤ (1 / 3 - ‖x₀‖) / 2 := min_le_left _ _
    have hρ2 : ρ ≤ (r₀ - η) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hρ3 : ρ ≤ 1 / 12 := (min_le_right _ _).trans (min_le_right _ _)
    have hball_sub : Metric.ball x₀ ρ ⊆ Ω := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      refine ⟨?_, ?_⟩
      · calc ‖z‖ = ‖(z - x₀) + x₀‖ := by abel_nf
          _ ≤ ‖z - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ < 1 / 3 := by linarith
      · have hlip := distS₀_sub_le hd x₀ z
        rw [norm_sub_rev] at hlip
        linarith
    refine ⟨ρ, hρ, hball_sub, fun φ hφ hφ_sub => ?_⟩
    have hφ_cs : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ρ)
        ((subset_tsupport _).trans (hφ_sub.trans Metric.ball_subset_closedBall))
    let f₀ : RealTest := laplacianTest hφ hφ_cs
    have hf₀_sub : tsupport (f₀ : E3 → ℝ) ⊆ Metric.ball x₀ ρ :=
      (laplacianTest_tsupport_subset hφ hφ_cs).trans hφ_sub
    have hf₀_cs : HasCompactSupport (f₀ : E3 → ℝ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ρ)
        ((subset_tsupport _).trans (hf₀_sub.trans Metric.ball_subset_closedBall))
    -- Separate ball x₀ ρ from q₂, q₃, q₄ using the plane reflection θ across (m₀, v)
    let y₀ : E3 := yProj d x₀
    let v : E3 := r₀⁻¹ • (x₀ - y₀)
    have hv : ‖v‖ = 1 := by
      dsimp [v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀_pos.le)]
      exact inv_mul_cancel₀ hr₀_pos.ne'
    let m₀ : E3 := y₀ + ((r₀ + η) / 2) • v
    let θ : EuclideanMotion := planeReflection m₀ v
    have hinner_x₀ : inner ℝ (x₀ - m₀) v = (r₀ - η) / 2 := by
      have hrew : x₀ - m₀ = (x₀ - y₀) - ((r₀ + η) / 2) • v := by dsimp [m₀]; abel
      have h1 : inner ℝ (x₀ - y₀) v = r₀ := by
        calc inner ℝ (x₀ - y₀) v = inner ℝ (x₀ - y₀) (r₀⁻¹ • (x₀ - y₀)) := rfl
          _ = r₀⁻¹ * inner ℝ (x₀ - y₀) (x₀ - y₀) := inner_smul_right _ _ _
          _ = r₀⁻¹ * r₀ ^ 2 := by rw [real_inner_self_eq_norm_sq]; rfl
          _ = r₀ := by field_simp [hr₀_pos.ne']
      have hv_self : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
      have h2 : inner ℝ (((r₀ + η) / 2) • v) v = (r₀ + η) / 2 := by
        rw [inner_smul_left, conj_trivial, hv_self, mul_one]
      rw [hrew, inner_sub_left, h1, h2]
      ring
    have hball_half : Metric.ball x₀ ρ ⊆ openHalfSpace m₀ v := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      change 0 < inner ℝ (z - m₀) v
      have hrew : z - m₀ = (z - x₀) + (x₀ - m₀) := by abel
      rw [hrew, inner_add_left, hinner_x₀]
      have hcs : |inner ℝ (z - x₀) v| ≤ ‖z - x₀‖ := by
        simpa [hv, mul_one] using abs_real_inner_le_norm (z - x₀) v
      linarith [(abs_le.mp hcs).1]
    have hθ_neg : ∀ z : E3, inner ℝ (θ.apply z - m₀) v = -inner ℝ (z - m₀) v := fun z => by
      dsimp [θ]
      rw [planeReflection_apply hv]
      have hrew : z - (2 * inner ℝ (z - m₀) v) • v - m₀ =
          (z - m₀) - (2 * inner ℝ (z - m₀) v) • v := by abel
      rw [hrew, inner_sub_left, inner_smul_left]
      simp only [conj_trivial, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
      ring
    have hq_neg_half : ∀ {t : ℝ}, t ∈ Icc (-(d / 2)) (d / 2) →
        ∀ z ∈ Metric.ball (t • e₁) η, inner ℝ (z - m₀) v < 0 := by
      intro t ht z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hrew : z - m₀ = (z - t • e₁) - (y₀ - t • e₁) - ((r₀ + η) / 2) • v := by
        dsimp [m₀]; abel
      rw [hrew, inner_sub_left, inner_sub_left, inner_smul_left]
      simp only [conj_trivial, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
      have hcs : inner ℝ (z - t • e₁) v ≤ ‖z - t • e₁‖ := by
        simpa [hv, mul_one] using real_inner_le_norm (z - t • e₁) v
      have hproj : 0 ≤ inner ℝ (y₀ - t • e₁) v := by
        dsimp [v, y₀]
        rw [real_inner_comm, inner_smul_left, conj_trivial]
        exact mul_nonneg (inv_nonneg.mpr hr₀_pos.le) (inner_sub_yProj_nonneg hd x₀ ht)
      linarith
    have hθq_half : ∀ {t : ℝ} {q : RealTest}, t ∈ Icc (-(d / 2)) (d / 2) →
        tsupport (q : E3 → ℝ) ⊆ Metric.ball (t • e₁) η →
        tsupport (motionTest θ q : E3 → ℝ) ⊆ openHalfSpace m₀ v := by
      intro t q ht hts z hz
      have hmem : θ.apply z ∈ tsupport (q : E3 → ℝ) := by
        have h1 := tsupport_motionTest_subset θ q hz
        simpa [θ, planeReflection_symm_apply hv] using h1
      have hneg := hq_neg_half ht (θ.apply z) (hts hmem)
      rw [hθ_neg z] at hneg
      change 0 < inner ℝ (z - m₀) v
      linarith
    -- Check Cov(f₀, θ^* f₀) = 0 and Cov(f₀, q_i) = 0
    have hcov_f₀_θf₀ : fieldCov ν₁ f₀ (motionTest θ f₀) = 0 := by
      have hdist : ∀ x ∈ tsupport (f₀ : E3 → ℝ), ∀ y ∈ tsupport (motionTest θ f₀ : E3 → ℝ),
          x ≠ y ∧ ‖x - y‖ < 1 := by
        intro x hx y hy
        have hxB : x ∈ Metric.ball x₀ ρ := hf₀_sub hx
        have hy'B : θ.apply y ∈ Metric.ball x₀ ρ := by
          have h1 := tsupport_motionTest_subset θ f₀ hy
          rw [mem_preimage, planeReflection_symm_apply hv] at h1
          exact hf₀_sub h1
        have hne_xy : x ≠ y := by
          intro hxy; subst hxy
          have h1 : 0 < inner ℝ (x - m₀) v := hball_half hxB
          have h2 : 0 < inner ℝ (θ.apply x - m₀) v := hball_half hy'B
          rw [hθ_neg x] at h2; linarith
        refine ⟨hne_xy, ?_⟩
        have hθ_isom : ‖θ.apply x₀ - y‖ = ‖x₀ - θ.apply y‖ := by
          have hy_eq : y = θ.apply (θ.apply y) := by
            dsimp only [θ]
            rw [← planeReflection_symm_apply hv]
            simp [EuclideanMotion.apply, EuclideanMotion.symm, map_add]
          conv_lhs => rw [hy_eq]
          unfold EuclideanMotion.apply
          rw [add_sub_add_right_eq_sub, ← map_sub, θ.rot.norm_map]
        have hθ_x₀ : ‖x₀ - θ.apply x₀‖ = r₀ - η := by
          dsimp [θ]; rw [planeReflection_apply hv]
          have hrew : x₀ - (x₀ - (2 * inner ℝ (x₀ - m₀) v) • v) = (r₀ - η) • v := by
            rw [hinner_x₀]; module
          rw [hrew, norm_smul, Real.norm_of_nonneg (by linarith), hv, mul_one]
        have hr₀_le : r₀ ≤ ‖x₀‖ + d / 2 := by
          have hy₀_norm : ‖y₀‖ ≤ d / 2 := by
            dsimp [y₀, yProj]; rw [norm_smul, Real.norm_eq_abs, norm_e₁, mul_one]
            exact abs_le.mpr (tProj_mem_Icc hd x₀)
          calc r₀ = ‖x₀ - y₀‖ := rfl
            _ ≤ ‖x₀‖ + ‖y₀‖ := norm_sub_le _ _
            _ ≤ ‖x₀‖ + d / 2 := by linarith
        have hx_dist : ‖x - x₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hxB
        have hy_dist : ‖x₀ - θ.apply y‖ < ρ := by
          simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hy'B
        calc ‖x - y‖ = ‖(x - x₀) + (x₀ - θ.apply x₀) + (θ.apply x₀ - y)‖ := by abel_nf
          _ ≤ ‖(x - x₀) + (x₀ - θ.apply x₀)‖ + ‖θ.apply x₀ - y‖ := norm_add_le _ _
          _ ≤ ‖x - x₀‖ + ‖x₀ - θ.apply x₀‖ + ‖θ.apply x₀ - y‖ := by
              linarith [norm_add_le (x - x₀) (x₀ - θ.apply x₀)]
          _ < ρ + (r₀ - η) + ρ := by rw [hθ_x₀, hθ_isom]; linarith
          _ < 1 := by linarith [hx₀.1, hd_small, hρ3, hη]
      rw [fieldCov_eq_inv_norm_of_dist_lt_one hrep₁ hae₁ fun x hx y hy => (hdist x hx y hy).2]
      have hpull : (∫ x : E3, ∫ y : E3, f₀ x * motionTest θ f₀ y * (a₁ / ‖x - y‖)) =
          a₁ * ∫ x : E3, ∫ y : E3, Δ φ x * motionTest θ f₀ y * ‖x - y‖⁻¹ := by
        rw [← integral_const_mul]
        congr 1; ext x
        rw [← integral_const_mul]
        congr 1; ext y
        rw [laplacianTest_apply]; ring
      rw [hpull, integral_laplacian_mul_inv_norm_eq_zero hφ hφ_cs
        (motionTest_hasCompactSupport θ hf₀_cs) fun x hx y hy => by
          intro hxy; subst hxy
          have h1 : 0 < inner ℝ (x - m₀) v := hball_half (hφ_sub hx)
          have h2 : θ.apply x ∈ Metric.ball x₀ ρ := by
            have := tsupport_motionTest_subset θ f₀ hy
            rw [mem_preimage, planeReflection_symm_apply hv] at this
            exact hf₀_sub this
          have h3 : 0 < inner ℝ (θ.apply x - m₀) v := hball_half h2
          rw [hθ_neg x] at h3; linarith, mul_zero]
    have hcov_f₀_q : ∀ {t : ℝ} {q : RealTest}, t ∈ Icc (-(d / 2)) (d / 2) →
        HasCompactSupport (q : E3 → ℝ) → tsupport (q : E3 → ℝ) ⊆ Metric.ball (t • e₁) η →
        fieldCov ν₁ f₀ q = 0 := by
      intro t q ht hqs hts
      have hdist : ∀ x ∈ tsupport φ, ∀ y ∈ tsupport (q : E3 → ℝ), x ≠ y ∧ ‖x - y‖ < 1 := by
        intro x hx y hy
        have hxΩ : x ∈ Ω := hball_sub (hφ_sub hx)
        have hyB := Metric.mem_ball.mp (hts hy)
        rw [dist_eq_norm] at hyB
        have hny_dist : distS₀ d y < η := (distS₀_le_norm_sub hd y ht).trans_lt hyB
        have hne_xy : x ≠ y := fun hxy => by subst hxy; linarith [hxΩ.2]
        have hte₁ : ‖t • e₁‖ ≤ d / 2 := by
          rw [norm_smul, Real.norm_eq_abs, norm_e₁, mul_one]; exact abs_le.mpr ht
        have hny : ‖y‖ < d / 2 + η := by
          calc ‖y‖ = ‖(y - t • e₁) + t • e₁‖ := by abel_nf
            _ ≤ ‖y - t • e₁‖ + ‖t • e₁‖ := norm_add_le _ _
            _ < η + d / 2 := by linarith
            _ = d / 2 + η := by ring
        exact ⟨hne_xy, by
          calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
            _ < 1 := by linarith [hxΩ.1, hd_small, hη_small]⟩
      rw [fieldCov_eq_inv_norm_of_dist_lt_one hrep₁ hae₁ fun x hx y hy =>
        (hdist x (laplacianTest_tsupport_subset hφ hφ_cs hx) y hy).2]
      have hpull : (∫ x : E3, ∫ y : E3, f₀ x * q y * (a₁ / ‖x - y‖)) =
          a₁ * ∫ x : E3, ∫ y : E3, Δ φ x * q y * ‖x - y‖⁻¹ := by
        rw [← integral_const_mul]; congr 1; ext x
        rw [← integral_const_mul]; congr 1; ext y
        rw [laplacianTest_apply]; ring
      rw [hpull, integral_laplacian_mul_inv_norm_eq_zero hφ hφ_cs hqs
        fun x hx y hy => (hdist x hx y hy).1, mul_zero]
    have hcov_f₀_q₂ : fieldCov ν₁ f₀ q₂ = 0 :=
      hcov_f₀_q (t := -(d / 2)) ⟨le_refl _, by linarith⟩ hq₂.1 hts₂
    have hcov_f₀_q₃ : fieldCov ν₁ f₀ q₃ = 0 :=
      hcov_f₀_q (t := 0) ⟨by linarith, by linarith⟩ hq₃.1 (by simpa [p₃] using hts₃)
    have hcov_f₀_q₄ : fieldCov ν₁ f₀ q₄ = 0 :=
      hcov_f₀_q (t := d / 2) ⟨by linarith, le_refl _⟩ hq₄.1 hts₄
    -- Reflection positivity Cauchy-Schwarz -> E[ξ(f₀) ξ(q₂) ξ(q₃) ξ(q₄)] = 0
    have hM4_zero : ∫ ξ : TemperedField, ξ f₀ * ξ q₂ * ξ q₃ * ξ q₄ ∂ν₁.toMeasure = 0 := by
      let g₂ : RealTest := motionTest θ q₂
      let g₃ : RealTest := motionTest θ q₃
      let g₄ : RealTest := motionTest θ q₄
      have hg₂_cs : HasCompactSupport (g₂ : E3 → ℝ) := motionTest_hasCompactSupport θ hq₂.1
      have hg₃_cs : HasCompactSupport (g₃ : E3 → ℝ) := motionTest_hasCompactSupport θ hq₃.1
      have hg₄_cs : HasCompactSupport (g₄ : E3 → ℝ) := motionTest_hasCompactSupport θ hq₄.1
      have hg₂_half : tsupport (g₂ : E3 → ℝ) ⊆ openHalfSpace m₀ v :=
        hθq_half (t := -(d / 2)) ⟨le_refl _, by linarith⟩ hts₂
      have hg₃_half : tsupport (g₃ : E3 → ℝ) ⊆ openHalfSpace m₀ v :=
        hθq_half (t := 0) ⟨by linarith, by linarith⟩ (by simpa [p₃] using hts₃)
      have hg₄_half : tsupport (g₄ : E3 → ℝ) ⊆ openHalfSpace m₀ v :=
        hθq_half (t := d / 2) ⟨by linarith, le_refl _⟩ hts₄
      have hθg₂ : motionTest θ g₂ = q₂ := motionTest_planeReflection_invol hv q₂
      have hθg₃ : motionTest θ g₃ = q₃ := motionTest_planeReflection_invol hv q₃
      have hθg₄ : motionTest θ g₄ = q₄ := motionTest_planeReflection_invol hv q₄
      -- By Euclidean invariance under θ, E[ξ(θ f₀) ξ(g₂) ξ(g₃) ξ(g₄)] = E[ξ(f₀) ξ(q₂) ξ(q₃) ξ(q₄)]
      have hcross_eq : (∫ ξ : TemperedField, ξ (motionTest θ f₀) * (ξ g₂ * ξ g₃ * ξ g₄) ∂ν₁.toMeasure) =
          ∫ ξ : TemperedField, ξ f₀ * ξ q₂ * ξ q₃ * ξ q₄ ∂ν₁.toMeasure := by
        have hmap : Measure.map (motionFieldMap θ) ν₁.toMeasure = ν₁.toMeasure :=
          congrArg ProbabilityMeasure.toMeasure (hEucl₁ θ)
        conv_rhs => rw [← hmap]
        have hmeas : AEStronglyMeasurable
            (fun ξ : TemperedField => ξ f₀ * ξ q₂ * ξ q₃ * ξ q₄)
            (Measure.map (motionFieldMap θ) ν₁.toMeasure) :=
          ((((continuous_eval_field f₀).mul (continuous_eval_field q₂)).mul
            (continuous_eval_field q₃)).mul (continuous_eval_field q₄)).aestronglyMeasurable
        rw [integral_map (motionFieldMap θ).continuous.measurable.aemeasurable hmeas]
        congr 1; ext ξ
        have hsymm_eq : ∀ f : RealTest, motionTest θ.symm f = motionTest θ f := fun f => by
          have h1 := motionTest_symm_cancel θ f
          have h2 := congr_arg (motionTest θ) h1
          rwa [motionTest_planeReflection_invol hv] at h2
        change ξ (motionTest θ f₀) * (ξ g₂ * ξ g₃ * ξ g₄) =
          ξ (motionTest θ.symm f₀) * ξ (motionTest θ.symm q₂) *
            ξ (motionTest θ.symm q₃) * ξ (motionTest θ.symm q₄)
        rw [hsymm_eq f₀, hsymm_eq q₂, hsymm_eq q₃, hsymm_eq q₄]
        ring
      let B_coef : ℝ := ∫ ξ : TemperedField, ξ f₀ * ξ q₂ * ξ q₃ * ξ q₄ ∂ν₁.toMeasure
      let C_coef : ℝ := ∫ ξ : TemperedField, ξ g₂ * ξ g₃ * ξ g₄ * (ξ q₂ * ξ q₃ * ξ q₄) ∂ν₁.toMeasure
      have hquad : ∀ a : ℝ, 0 ≤ 2 * a * B_coef + C_coef := by
        intro a
        have hP_supp : (twoTermPoly a 1 f₀ g₂ g₃ g₄).SupportedIn (openHalfSpace m₀ v) :=
          twoTermPoly_supportedIn a 1 ⟨hf₀_cs, hf₀_sub.trans hball_half⟩
            ⟨hg₂_cs, hg₂_half⟩ ⟨hg₃_cs, hg₃_half⟩ ⟨hg₄_cs, hg₄_half⟩
        have h0 : 0 ≤ ∫ ξ : TemperedField,
            (twoTermPoly a 1 f₀ g₂ g₃ g₄).eval ξ *
              ((twoTermPoly a 1 f₀ g₂ g₃ g₄).transform θ).eval ξ ∂ν₁.toMeasure :=
          hRP₁ m₀ v hv (twoTermPoly a 1 f₀ g₂ g₃ g₄) hP_supp
        simp_rw [twoTermPoly_eval, twoTermPoly_transform_eval, hθg₂, hθg₃, hθg₄] at h0
        have hint1 : Integrable (fun ξ : TemperedField =>
            a ^ 2 * (ξ f₀ * ξ (motionTest θ f₀))) ν₁.toMeasure := by
          have h := ((hpow₁ f₀ hf₀_cs 1).add (hpow₁ (motionTest θ f₀)
            (motionTest_hasCompactSupport θ hf₀_cs) 1)).const_mul (a ^ 2)
          refine h.mono' (continuous_const.mul ((continuous_eval_field f₀).mul
            (continuous_eval_field (motionTest θ f₀)))).aestronglyMeasurable
            (Eventually.of_forall fun ξ => ?_)
          change ‖a ^ 2 * (ξ f₀ * ξ (motionTest θ f₀))‖ ≤
            a ^ 2 * ((ξ f₀) ^ 2 + (ξ (motionTest θ f₀)) ^ 2)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg a), abs_mul]
          have := sq_nonneg (|ξ f₀| - |ξ (motionTest θ f₀)|)
          have hle : |ξ f₀| * |ξ (motionTest θ f₀)| ≤ (ξ f₀) ^ 2 + (ξ (motionTest θ f₀)) ^ 2 := by
            nlinarith [sq_abs (ξ f₀), sq_abs (ξ (motionTest θ f₀))]
          exact mul_le_mul_of_nonneg_left hle (sq_nonneg a)
        have hint2 : Integrable (fun ξ : TemperedField =>
            a * (ξ f₀ * ξ q₂ * ξ q₃ * ξ q₄)) ν₁.toMeasure :=
          (integrable_mul4_of_even_pow hpow₁ hf₀_cs hq₂.1 hq₃.1 hq₄.1).const_mul a
        have hint3 : Integrable (fun ξ : TemperedField =>
            a * (ξ (motionTest θ f₀) * (ξ g₂ * ξ g₃ * ξ g₄))) ν₁.toMeasure := by
          have h := (integrable_mul4_of_even_pow hpow₁ (motionTest_hasCompactSupport θ hf₀_cs)
            hg₂_cs hg₃_cs hg₄_cs).const_mul a
          refine h.congr (Eventually.of_forall fun ξ => by ring)
        have hint4 : Integrable (fun ξ : TemperedField =>
            ξ g₂ * ξ g₃ * ξ g₄ * (ξ q₂ * ξ q₃ * ξ q₄)) ν₁.toMeasure :=
          integrable_mul6_of_even_pow hpow₁ hg₂_cs hg₃_cs hg₄_cs hq₂.1 hq₃.1 hq₄.1
        have hexp : (fun ξ : TemperedField =>
            (a * ξ f₀ + 1 * (ξ g₂ * ξ g₃ * ξ g₄)) *
              (a * ξ (motionTest θ f₀) + 1 * (ξ q₂ * ξ q₃ * ξ q₄))) =
            fun ξ =>
              ((a ^ 2 * (ξ f₀ * ξ (motionTest θ f₀)) + a * (ξ f₀ * ξ q₂ * ξ q₃ * ξ q₄)) +
                a * (ξ (motionTest θ f₀) * (ξ g₂ * ξ g₃ * ξ g₄))) +
              ξ g₂ * ξ g₃ * ξ g₄ * (ξ q₂ * ξ q₃ * ξ q₄) := by
          ext ξ; ring
        rw [hexp] at h0
        have ha1 := integral_add ((hint1.add hint2).add hint3) hint4
        have ha2 := integral_add (hint1.add hint2) hint3
        have ha3 := integral_add hint1 hint2
        dsimp only [Pi.add_apply] at ha1 ha2 ha3
        rw [ha1, ha2, ha3, integral_const_mul, integral_const_mul, integral_const_mul] at h0
        have hA0 : ∫ ξ : TemperedField, ξ f₀ * ξ (motionTest θ f₀) ∂ν₁.toMeasure = 0 := by
          unfold fieldCov at hcov_f₀_θf₀
          simp only [hmean₁, sub_zero] at hcov_f₀_θf₀
          exact hcov_f₀_θf₀
        rw [hA0, mul_zero, zero_add, hcross_eq] at h0
        dsimp only [B_coef, C_coef]
        linarith
      by_contra hne
      have hB_ne : B_coef ≠ 0 := hne
      have hbad := hquad (-(C_coef + 1) / (2 * B_coef))
      have hcalc : 2 * (-(C_coef + 1) / (2 * B_coef)) * B_coef + C_coef = -1 := by
        field_simp [hB_ne]; ring
      linarith
    -- Hence Λ f₀ = 0, so ∫_{ball x₀ ρ} u · Δφ = 0
    have hΛ_zero : (-1 / 2 : ℝ) * fieldFourthCumulant ν₁ f₀
        (shiftedProfile (-(d / 2) • e₁) η hη)
        (shiftedProfile (0 : E3) η hη)
        (shiftedProfile ((d / 2) • e₁) η hη) = 0 := by
      unfold fieldFourthCumulant
      simp only [hmean₁, sub_zero]
      change (-1 / 2 : ℝ) *
        ((∫ ξ : TemperedField, ξ f₀ * ξ q₂ * ξ q₃ * ξ q₄ ∂ν₁.toMeasure) -
          fieldCov ν₁ f₀ q₂ * fieldCov ν₁ q₃ q₄ -
          fieldCov ν₁ f₀ q₃ * fieldCov ν₁ q₂ q₄ -
          fieldCov ν₁ f₀ q₄ * fieldCov ν₁ q₂ q₃) = 0
      rw [hM4_zero, hcov_f₀_q₂, hcov_f₀_q₃, hcov_f₀_q₄]
      ring
    have hu_eq : ∫ y in Metric.ball x₀ ρ, u y * Δ φ y = ∫ y in B, u y * f₀ y := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet,
        ← integral_indicator Metric.isOpen_ball.measurableSet]
      congr 1; ext y
      by_cases hy : y ∈ Metric.ball x₀ ρ
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hΩ_sub (hball_sub hy)), laplacianTest_apply]
      · rw [Set.indicator_of_notMem hy]
        have h0 : f₀ y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hf₀_sub hm)
        by_cases hyB : y ∈ B
        · rw [Set.indicator_of_mem hyB, h0, mul_zero]
        · rw [Set.indicator_of_notMem hyB]
    rw [hu_eq, ← hu_rep f₀ (hf₀_sub.trans (hball_sub.trans hΩ_sub)), hΛ_zero]

/-- Normalized core contradiction for Lemma 3 after rescaling `b₀ = 1`. -/
private lemma lemma_3_normalized
    {ν₁ : FieldLaw} {k₁ : ℝ → ℝ} {a₁ c₁ c_lim : ℝ}
    (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (hc_lim : 0 < c_lim)
    (hmean₁ : ∀ f : RealTest, fieldMean ν₁ f = 0)
    (hEucl₁ : IsEuclideanInvariant ν₁)
    (hRP₁ : IsReflectionPositive ν₁)
    (hpow₁ : ∀ f : RealTest, HasCompactSupport (f : E3 → ℝ) → ∀ p : ℕ,
      Integrable (fun ξ : TemperedField => (ξ f) ^ (2 * p)) ν₁.toMeasure)
    (hrep₁ : RepresentsCovDensity ν₁ (fun x => k₁ ‖x‖))
    (hae₁ : ∀ᵐ z : E3 ∂(volume.restrict (Metric.ball (0 : E3) 1)), k₁ ‖z‖ = a₁ / ‖z‖)
    (hpaired₁ : ∀ q₁ q₂ q₃ q₄ : RealTest,
      (∀ x, 0 ≤ q₁ x) → (∀ x, 0 ≤ q₂ x) → (∀ x, 0 ≤ q₃ x) → (∀ x, 0 ≤ q₄ x) →
      let D := (-1 / 2 : ℝ) * fieldFourthCumulant ν₁ q₁ q₂ q₃ q₄
      0 ≤ D ∧ D ≤ fieldCov ν₁ q₁ q₂ * fieldCov ν₁ q₃ q₄ ∧
        D ≤ fieldCov ν₁ q₁ q₃ * fieldCov ν₁ q₂ q₄ ∧
        D ≤ fieldCov ν₁ q₁ q₄ * fieldCov ν₁ q₂ q₃)
    (hlim_lower₁ : ∀ (d : ℝ), 0 < d → d ≤ 1 / 2 →
      ∀ q₁ q₂ q₃ q₄ : RealTest,
        IsProfile q₁ → IsProfile q₂ → IsProfile q₃ → IsProfile q₄ →
        tsupport (q₁ : E3 → ℝ) ⊆ cube d → tsupport (q₂ : E3 → ℝ) ⊆ cube d →
        tsupport (q₃ : E3 → ℝ) ⊆ cube d → tsupport (q₄ : E3 → ℝ) ⊆ cube d →
        c_lim * (c₁ / d) ^ 2 ≤ (-1 / 2 : ℝ) * fieldFourthCumulant ν₁ q₁ q₂ q₃ q₄) :
    False := by
  let C₂ : ℝ := 16 * a₁ ^ 2
  let C₂' : ℝ := 40 * a₁ ^ 2
  let c_low : ℝ := c_lim * c₁ ^ 2
  have hC₂ : 0 < C₂ := by positivity
  have hC₂' : 0 < C₂' := by positivity
  have hc_low : 0 < c_low := mul_pos hc_lim (sq_pos_of_pos hc₁)
  let d : ℝ := min (1 / 200) (c_low / (3 * C₂'))
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd_small : d < 1 / 100 := (min_le_left _ _).trans_lt (by norm_num)
  have hd_half : d ≤ 1 / 2 := by linarith
  have hd_bound : C₂' * d ≤ c_low / 3 := by
    have h1 : d ≤ c_low / (3 * C₂') := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hC₂'.le
    have h3 : C₂' * (c_low / (3 * C₂')) = c_low / 3 := by field_simp
    linarith
  let M_log : ℝ := max 8 (3 * (16 * C₂ / 7) / c_low + 1)
  have hM_log8 : 8 ≤ M_log := le_max_left _ _
  have hM_log_pos : 0 < M_log := by linarith
  let η : ℝ := d / (4 * Real.exp M_log)
  have hη : 0 < η := div_pos hd (by positivity)
  have hη_small : η < d / 32 := by
    have hexp : 9 ≤ Real.exp M_log := by linarith [Real.add_one_le_exp M_log]
    dsimp [η]
    exact div_lt_div_of_pos_left hd (by norm_num) (by linarith)
  have hlog_eq : Real.log (d / (4 * η)) = M_log := by
    have hrat : d / (4 * η) = Real.exp M_log := by dsimp [η]; field_simp
    rw [hrat, Real.log_exp]
  have hη_bound : (16 * C₂ / 7) / Real.log (d / (4 * η)) < c_low / 3 := by
    rw [hlog_eq]
    have hgt : 3 * (16 * C₂ / 7) / c_low < M_log :=
      lt_of_lt_of_le (by linarith) (le_max_right 8 _)
    rw [div_lt_iff₀ hM_log_pos]
    have hmul := mul_lt_mul_of_pos_right hgt (div_pos hc_low (by norm_num : (0 : ℝ) < 3))
    have hsimp : 3 * (16 * C₂ / 7) / c_low * (c_low / 3) = 16 * C₂ / 7 := by field_simp
    linarith
  let p₂ : E3 := -(d / 2) • e₁
  let p₃ : E3 := (0 : E3)
  let p₄ : E3 := (d / 2) • e₁
  let q₂ : RealTest := shiftedProfile p₂ η hη
  let q₃ : RealTest := shiftedProfile p₃ η hη
  let q₄ : RealTest := shiftedProfile p₄ η hη
  have hq₂ : IsProfile q₂ := shiftedProfile_isProfile p₂ η hη
  have hq₃ : IsProfile q₃ := shiftedProfile_isProfile p₃ η hη
  have hq₄ : IsProfile q₄ := shiftedProfile_isProfile p₄ η hη
  have hts₂ : tsupport (q₂ : E3 → ℝ) ⊆ Metric.ball p₂ η := shiftedProfile_tsupport_subset p₂ η hη
  have hts₃ : tsupport (q₃ : E3 → ℝ) ⊆ Metric.ball p₃ η := shiftedProfile_tsupport_subset p₃ η hη
  have hts₄ : tsupport (q₄ : E3 → ℝ) ⊆ Metric.ball p₄ η := shiftedProfile_tsupport_subset p₄ η hη
  have hts_cube : ∀ {c : E3} {q : RealTest}, ‖c‖ ≤ d / 2 →
      tsupport (q : E3 → ℝ) ⊆ Metric.ball c η → tsupport (q : E3 → ℝ) ⊆ cube d := by
    intro c q hc hts x hx
    have hxb := Metric.mem_ball.mp (hts hx)
    rw [dist_eq_norm] at hxb
    have hnx : ‖x‖ ≤ d := by
      calc ‖x‖ = ‖(x - c) + c‖ := by abel_nf
        _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ η + d / 2 := add_le_add hxb.le hc
        _ ≤ d := by linarith
    exact (supNorm_le_norm x).trans hnx
  have hp₂_norm : ‖p₂‖ = d / 2 := by
    dsimp [p₂]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hd), norm_e₁, mul_one]
  have hp₄_norm : ‖p₄‖ = d / 2 := by
    dsimp [p₄]; rw [norm_smul, Real.norm_of_nonneg (half_pos hd).le, norm_e₁, mul_one]
  have hts₂_cube : tsupport (q₂ : E3 → ℝ) ⊆ cube d := hts_cube hp₂_norm.le hts₂
  have hts₃_cube : tsupport (q₃ : E3 → ℝ) ⊆ cube d := hts_cube (by simp [p₃]; positivity) hts₃
  have hts₄_cube : tsupport (q₄ : E3 → ℝ) ⊆ cube d := hts_cube hp₄_norm.le hts₄
  let Λ : RealTest → ℝ := fun q => (-1 / 2 : ℝ) * fieldFourthCumulant ν₁ q q₂ q₃ q₄
  let B : Set E3 := Metric.ball (0 : E3) (1 / 3)
  let Ω : Set E3 := {x : E3 | ‖x‖ < 1 / 3 ∧ η < distS₀ d x}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const (continuous_distS₀ d))
  have hΩ_sub : Ω ⊆ B := fun x hx => by rw [Metric.mem_ball, dist_zero_right]; exact hx.1
  obtain ⟨u, hu_int, hu_rep, hu_B, hu_A⟩ :=
    lemma_3_density_on_ball ha₁ hd hd_small hη hη_small hmean₁ hpow₁ hrep₁ hae₁ hpaired₁
  have hweak_loc :=
    lemma_3_weak_harmonic_on_Omega hd hd_small hη hη_small hmean₁ hEucl₁ hRP₁ hpow₁ hrep₁ hae₁ hu_rep
  -- Glue local smooth harmonic representatives into U on Ω
  obtain ⟨U, hU_harm, hU_B, hU_A, hU_ae⟩ :=
    exists_classical_harmonic_on_open hΩ_open hΩ_sub hu_int hu_B hu_A hweak_loc
  -- Step 6: 3D maximum principle on K = {x | ‖x‖ ≤ 1/4 ∧ 2η ≤ distS₀ d x}
  let K : Set E3 := {x : E3 | ‖x‖ ≤ 1 / 4 ∧ 2 * η ≤ distS₀ d x}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_distS₀ d))
  have hK_sub_ball : K ⊆ Metric.closedBall (0 : E3) (1 / 4) := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx.1
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : E3) (1 / 4)).of_isClosed_subset hK_closed hK_sub_ball
  have hK_sub_Ω : K ⊆ Ω := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let α : ℝ := C₂ / (d ^ 2 * Real.log (d / (4 * η)))
  have hlog_pos : 0 < Real.log (d / (4 * η)) := by rw [hlog_eq]; exact hM_log_pos
  have hα_pos : 0 < α := div_pos hC₂ (mul_pos (sq_pos_of_pos hd) hlog_pos)
  let w : E3 → ℝ := fun x => U x - α * segPot d x
  have hw_cd2 : ∀ y ∈ K, ContDiffAt ℝ 2 w y ∧ Δ w y = 0 := by
    intro y hy
    have hyΩ : y ∈ Ω := hK_sub_Ω hy
    have hUy : ContDiffAt ℝ 2 U y := (hU_harm y hyΩ).1.of_le (by simp)
    have hpy := segPot_harmonic_off_segment hd (show 0 < distS₀ d y by linarith [hy.2])
    exact laplacian_sub_mul_eq_zero hUy hpy.1 (hU_harm y hyΩ).2 hpy.2
  have hw_cont : ContinuousOn w K := fun y hy => (hw_cd2 y hy).1.continuousAt.continuousWithinAt
  have hw_bdry : ∀ y ∈ K, y ∉ interior K → w y ≤ C₂' / d := by
    intro y hy hnot
    let W : Set E3 := {z : E3 | ‖z‖ < 1 / 4 ∧ 2 * η < distS₀ d z}
    have hW_open : IsOpen W :=
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const (continuous_distS₀ d))
    have hW_sub : W ⊆ interior K :=
      interior_maximal (fun z hz => ⟨hz.1.le, hz.2.le⟩) hW_open
    have hyW : y ∉ W := fun hm => hnot (hW_sub hm)
    have hcase : ‖y‖ = 1 / 4 ∨ distS₀ d y = 2 * η := by
      by_contra hneither; push Not at hneither
      exact hyW ⟨lt_of_le_of_ne hy.1 hneither.1, lt_of_le_of_ne hy.2 (Ne.symm hneither.2)⟩
    rcases hcase with hsph | htube
    · have hU_le : U y ≤ C₂' / d := hU_A y (hK_sub_Ω hy) (by linarith)
      have hp_nn : 0 ≤ segPot d y := segPot_nonneg hd y
      dsimp only [w]; nlinarith
    · have hU_le : U y ≤ C₂ / d ^ 2 := (hU_B y (hK_sub_Ω hy)).2
      have hp_ge : Real.log (d / (4 * η)) ≤ segPot d y := segPot_ge_log_on_bdry hd hη htube
      have hαp : C₂ / d ^ 2 ≤ α * segPot d y := by
        have h1 := mul_le_mul_of_nonneg_left hp_ge hα_pos.le
        have h2 : α * Real.log (d / (4 * η)) = C₂ / d ^ 2 := by
          dsimp [α]; field_simp [hlog_pos.ne']
        linarith
      dsimp only [w]; linarith [show 0 ≤ C₂' / d by positivity]
  have hmax_K : ∀ x ∈ K, U x ≤ C₂' / d + α * segPot d x := by
    intro x hx
    have h := maximum_principle_E3 hK_compact hw_cont
      (fun y hy => ⟨(hw_cd2 y (interior_subset hy)).1, (hw_cd2 y (interior_subset hy)).2.ge⟩)
      hw_bdry hx
    dsimp only [w] at h; linarith
  -- Step 7: Test against q₁ supported in ball ((d/2) • e₂) (d/16) ⊆ K to reach contradiction!
  let q₁ : RealTest := shiftedProfile ((d / 2) • e₂) (d / 16) (by positivity)
  have hq₁ : IsProfile q₁ := shiftedProfile_isProfile ((d / 2) • e₂) (d / 16) (by positivity)
  have hts₁ : tsupport (q₁ : E3 → ℝ) ⊆ Metric.ball ((d / 2) • e₂) (d / 16) :=
    shiftedProfile_tsupport_subset ((d / 2) • e₂) (d / 16) (by positivity)
  have hball₁_K : Metric.ball ((d / 2) • e₂) (d / 16) ⊆ K := by
    intro x hx
    have hxB := Metric.mem_ball.mp hx
    rw [dist_eq_norm] at hxB
    have hce₂ : ‖(d / 2) • e₂‖ = d / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (half_pos hd).le, norm_e₂, mul_one]
    refine ⟨?_, ?_⟩
    · calc ‖x‖ = ‖(x - (d / 2) • e₂) + (d / 2) • e₂‖ := by abel_nf
        _ ≤ ‖x - (d / 2) • e₂‖ + ‖(d / 2) • e₂‖ := norm_add_le _ _
        _ ≤ d / 16 + d / 2 := by linarith
        _ ≤ 1 / 4 := by linarith
    · have hx1 : 7 * d / 16 ≤ x 1 := by
        have hcoord : |(x - (d / 2) • e₂) 1| ≤ ‖x - (d / 2) • e₂‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - (d / 2) • e₂) 1
        have hval : (x - (d / 2) • e₂) 1 = x 1 - d / 2 := by simp [e₂_apply_one]
        rw [hval] at hcoord
        linarith [(abs_le.mp (hcoord.trans hxB.le)).1]
      have hdist_ge : 7 * d / 16 ≤ distS₀ d x := by
        unfold distS₀ yProj
        have hcoord : |(x - tProj d x • e₁) 1| ≤ ‖x - tProj d x • e₁‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - tProj d x • e₁) 1
        have hval : (x - tProj d x • e₁) 1 = x 1 := by simp [e₁_apply_one]
        rw [hval] at hcoord
        exact hx1.trans ((le_abs_self (x 1)).trans hcoord)
      linarith
  have hts₁_cube : tsupport (q₁ : E3 → ℝ) ⊆ cube d := by
    intro x hx
    have hxB := Metric.mem_ball.mp (hts₁ hx)
    rw [dist_eq_norm] at hxB
    have hce₂ : ‖(d / 2) • e₂‖ = d / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (half_pos hd).le, norm_e₂, mul_one]
    have hnx : ‖x‖ ≤ d := by
      calc ‖x‖ = ‖(x - (d / 2) • e₂) + (d / 2) • e₂‖ := by abel_nf
        _ ≤ ‖x - (d / 2) • e₂‖ + ‖(d / 2) • e₂‖ := norm_add_le _ _
        _ ≤ d / 16 + d / 2 := by linarith
        _ ≤ d := by linarith
    exact (supNorm_le_norm x).trans hnx
  -- Upper bound on Λ q₁ from hmax_K + segPot_le_on_test_ball
  let M_up : ℝ := C₂' / d + α * (16 / 7)
  have hΛ_q₁_le : Λ q₁ ≤ M_up := by
    have hts₁_K : tsupport (q₁ : E3 → ℝ) ⊆ K := hts₁.trans hball₁_K
    have hts₁_B : tsupport (q₁ : E3 → ℝ) ⊆ B := hts₁_K.trans (hK_sub_Ω.trans hΩ_sub)
    dsimp only [Λ, q₂, q₃, q₄, p₂, p₃, p₄]
    rw [hu_rep q₁ hts₁_B]
    have hae_K : ∀ᵐ x ∂(volume.restrict K), U x = u x := hU_ae K hK_compact hK_sub_Ω
    have hae_K' : ∀ᵐ x ∂volume, x ∈ K → U x = u x :=
      (ae_restrict_iff' hK_closed.measurableSet).mp hae_K
    have hae_le : ∀ᵐ x ∂(volume.restrict B), u x * q₁ x ≤ M_up * q₁ x := by
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
      filter_upwards [hae_K'] with x hxK _
      by_cases hx1 : x ∈ tsupport (q₁ : E3 → ℝ)
      · have hxmemK : x ∈ K := hts₁_K hx1
        rw [← hxK hxmemK]
        have hUx : U x ≤ M_up := by
          have h1 := hmax_K x hxmemK
          have h2 := mul_le_mul_of_nonneg_left (segPot_le_on_test_ball hd (hts₁ hx1)) hα_pos.le
          dsimp only [M_up]; linarith
        exact mul_le_mul_of_nonneg_right hUx (hq₁.2.1 x)
      · rw [image_eq_zero_of_notMem_tsupport hx1, mul_zero, mul_zero]
    have huq₁_int : IntegrableOn (fun x => u x * q₁ x) B volume := by
      refine (hu_int.abs.const_mul ‖q₁.toBoundedContinuousFunction‖).mono'
        (hu_int.aestronglyMeasurable.mul q₁.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (q₁.toBoundedContinuousFunction.norm_coe_le_norm x) (abs_nonneg _)
    have hint_q₁_B : ∫ x in B, q₁ x = 1 := by
      have h1 : ∫ x in B, q₁ x = ∫ x : E3, q₁ x := by
        rw [← integral_indicator Metric.isOpen_ball.measurableSet]
        congr 1; ext x
        by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          exact (image_eq_zero_of_notMem_tsupport fun hm => hx (hts₁_B hm)).symm
      rw [h1, hq₁.2.2]
    calc ∫ x in B, u x * q₁ x
        ≤ ∫ x in B, M_up * q₁ x :=
          integral_mono_ae huq₁_int (q₁.integrable.integrableOn.const_mul M_up) hae_le
      _ = M_up := by rw [integral_const_mul, hint_q₁_B, mul_one]
  -- Lower bound on Λ q₁ from hlim_lower₁
  have hΛ_q₁_ge : c_low / d ^ 2 ≤ Λ q₁ := by
    have h := hlim_lower₁ d hd hd_half q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄
      hts₁_cube hts₂_cube hts₃_cube hts₄_cube
    have heq : c_lim * (c₁ / d) ^ 2 = c_low / d ^ 2 := by dsimp [c_low]; ring
    rwa [heq] at h
  -- Final contradiction: multiply by d² > 0
  have hcomb : c_low / d ^ 2 ≤ M_up := hΛ_q₁_ge.trans hΛ_q₁_le
  have hmul := mul_le_mul_of_nonneg_right hcomb (sq_nonneg d)
  have hlhs : c_low / d ^ 2 * d ^ 2 = c_low := div_mul_cancel₀ c_low (pow_ne_zero 2 hd.ne')
  have hrhs : M_up * d ^ 2 = C₂' * d + (16 * C₂ / 7) / Real.log (d / (4 * η)) := by
    have h1 : C₂' / d * d ^ 2 = C₂' * d := by
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ hd.ne']
    have h2 : α * (16 / 7) * d ^ 2 = (16 * C₂ / 7) / Real.log (d / (4 * η)) := by
      dsimp only [α]
      rw [mul_right_comm, div_mul_eq_mul_div, mul_comm C₂ (d ^ 2),
        mul_div_mul_left _ _ (pow_ne_zero 2 hd.ne')]
      ring
    dsimp only [M_up]
    rw [add_mul, h1, h2]
  linarith

/-- **Lemma 3** (Section 4): No accumulation law of `X_R / √A(R)` as `R → ∞` has a radial
displacement covariance density `k` with `k(t) = a₀ / t` a.e. on `(0, b₀)` for `a₀, b₀ > 0`. -/
theorem lemma_3_proved
    (S : Phi4Setup)
    (hZ : ZhaoInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs) :
    Lemma3Conclusion S.criticalLaw := by
  intro G hrepG ν hacc k hrepk
  rintro ⟨a₀, b₀, ha₀, hb₀, hk_ae⟩
  obtain ⟨st1⟩ := step1_transfer S hZ hK hH hG
  have hA_eq : ∀ r : ℝ, cubeAverage G r = cubeAverage st1.G r :=
    (cubeAverage_eq_of_representsCovDensity hrepG st1.hrep).2
  obtain ⟨R, hR, hRtop, htendG⟩ := hacc
  have htend : Tendsto
      (fun j => rescaledFieldLaw S.criticalLaw (R j)
        (lt_of_lt_of_le zero_lt_one (hR j)) (Real.sqrt (cubeAverage st1.G (R j))))
      atTop (𝓝 ν) := by
    simpa only [hA_eq] using htendG
  obtain ⟨data⟩ := accumulation_limit_data_A S hZ hK hH hG st1 ν R hR hRtop htend
  have hlem2 := lemma_2_proved S hZ hK hH hG hPW hStd
  obtain ⟨hEucl, hRP⟩ := hlem2.2.2 G hrepG ν ⟨R, hR, hRtop, htendG⟩
  have hpow_ν : ∀ f : RealTest, HasCompactSupport (f : E3 → ℝ) → ∀ p : ℕ,
      Integrable (fun ξ : TemperedField => (ξ f) ^ (2 * p)) ν.toMeasure :=
    fun f hf p => integrable_even_pow_of_accum S st1 hR htend data hf p
  let ν₁ : FieldLaw := rescaledFieldLaw ν b₀ hb₀ 1
  let k₁ : ℝ → ℝ := fun t => k (b₀ * t)
  let a₁ : ℝ := a₀ / b₀
  have ha₁ : 0 < a₁ := div_pos ha₀ hb₀
  have hmean₁ : ∀ f : RealTest, fieldMean ν₁ f = 0 := fun f => by
    rw [fieldMean_rescaled, data.hmean_zero, mul_zero]
  have hEucl₁ : IsEuclideanInvariant ν₁ := isEuclideanInvariant_rescaled hEucl b₀ hb₀
  have hRP₁ : IsReflectionPositive ν₁ := isReflectionPositive_rescaled hRP b₀ hb₀
  have hpow₁ : ∀ f : RealTest, HasCompactSupport (f : E3 → ℝ) → ∀ p : ℕ,
      Integrable (fun ξ : TemperedField => (ξ f) ^ (2 * p)) ν₁.toMeasure := by
    intro f hf p
    unfold ν₁ rescaledFieldLaw
    rw [ProbabilityMeasure.toMeasure_map]
    refine (integrable_map_measure
      ((continuous_eval_field f).pow (2 * p)).aestronglyMeasurable
      (scaleFieldMap b₀ hb₀ 1).continuous.measurable.aemeasurable).mpr ?_
    have hfn : (fun ξ : TemperedField => (scaleFieldMap b₀ hb₀ 1 ξ f) ^ (2 * p)) =
        fun ξ => (ξ (dilateTest b₀ hb₀ f)) ^ (2 * p) := by
      ext ξ; simp [scaleFieldMap_apply]
    change Integrable (fun ξ : TemperedField => (scaleFieldMap b₀ hb₀ 1 ξ f) ^ (2 * p)) ν.toMeasure
    rw [hfn]
    exact hpow_ν (dilateTest b₀ hb₀ f) (dilateTest_hasCompactSupport hb₀ hf) p
  have hrep₁ : RepresentsCovDensity ν₁ (fun x => k₁ ‖x‖) := by
    refine ⟨?_, fun f h => ?_⟩
    · have hEq : (fun x : E3 => k₁ ‖x‖) = (fun y : E3 => k ‖y‖) ∘ (fun x : E3 => b₀ • x) := by
        ext x; simp [k₁, norm_smul, Real.norm_of_nonneg hb₀.le]
      rw [hEq]
      intro x
      obtain ⟨s, hs, hint_s⟩ := hrepk.1 (b₀ • x)
      obtain ⟨r, hr, hsub_s⟩ := Metric.mem_nhds_iff.mp hs
      have hint : IntegrableOn (fun y : E3 => k ‖y‖) (Metric.ball (b₀ • x) r) volume :=
        hint_s.mono_set hsub_s
      refine ⟨Metric.ball x (b₀⁻¹ * r), Metric.ball_mem_nhds x (mul_pos (inv_pos.mpr hb₀) hr), ?_⟩
      have hsmul_int : IntegrableOn (fun z : E3 => k ‖b₀ • z‖) (Metric.ball x (b₀⁻¹ * r)) volume := by
        have hsub : (fun z : E3 => b₀ • z) ⁻¹' Metric.ball (b₀ • x) r = Metric.ball x (b₀⁻¹ * r) := by
          ext z
          simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, ← smul_sub, norm_smul,
            Real.norm_of_nonneg hb₀.le]
          constructor
          · intro h1; have := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hb₀)
            rwa [← mul_assoc, inv_mul_cancel₀ hb₀.ne', one_mul] at this
          · intro h1; have := mul_lt_mul_of_pos_left h1 hb₀
            rwa [← mul_assoc, mul_inv_cancel₀ hb₀.ne', one_mul] at this
        have hcomp := (integrable_comp_smul_iff (f := (Metric.ball (b₀ • x) r).indicator
          (fun y : E3 => k ‖y‖)) (μ := volume) hb₀.ne').mpr
          ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hint)
        rw [← integrable_indicator_iff Metric.isOpen_ball.measurableSet]
        refine hcomp.congr (Eventually.of_forall fun z => ?_)
        dsimp only
        by_cases hz : z ∈ Metric.ball x (b₀⁻¹ * r)
        · have hz' : b₀ • z ∈ Metric.ball (b₀ • x) r := by rwa [← hsub] at hz
          rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
        · have hz' : b₀ • z ∉ Metric.ball (b₀ • x) r := by rwa [← hsub] at hz
          rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
      exact hsmul_int
    · rw [rescaled_cov_eq_integral data.hmean_zero hrepk b₀ hb₀ 1 zero_lt_one f h]
      congr 1; ext u; congr 1; ext v
      simp [k₁, norm_smul, Real.norm_of_nonneg hb₀.le]
  have hk₁_Ioo : ∀ᵐ t : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)), k₁ t = a₁ / t := by
    rw [ae_restrict_iff' measurableSet_Ioo] at hk_ae ⊢
    have hqmp : QuasiMeasurePreserving (fun t : ℝ => b₀ * t) volume volume := by
      refine ⟨(continuous_const_mul b₀).measurable.aemeasurable, ?_⟩
      have hmap : Measure.map (fun t : ℝ => b₀ * t) (volume : Measure ℝ) =
          ENNReal.ofReal |b₀⁻¹| • (volume : Measure ℝ) := by
        ext s hs
        rw [Measure.map_apply (continuous_const_mul b₀).measurable hs]
        have hpre : (fun t : ℝ => b₀ * t) ⁻¹' s = b₀⁻¹ • s := by
          ext t; simp [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hb₀.ne')]
        rw [hpre, Measure.addHaar_smul, smul_apply, smul_eq_mul]
        simp [abs_inv]
      rw [hmap]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    filter_upwards [hqmp.ae hk_ae] with t ht htIoo
    have hbt : b₀ * t ∈ Ioo (0 : ℝ) b₀ := ⟨mul_pos hb₀ htIoo.1, by nlinarith [htIoo.2]⟩
    have hval := ht hbt
    change k (b₀ * t) = a₀ / b₀ / t
    rw [hval, div_div]
  have hae₁ : ∀ᵐ z : E3 ∂(volume.restrict (Metric.ball (0 : E3) 1)), k₁ ‖z‖ = a₁ / ‖z‖ :=
    ae_ball_of_ae_Ioo_norm hk₁_Ioo
  let c₁ : ℝ := a₁ * ∫ u in cube 1, ‖u‖⁻¹
  have hc₁ : 0 < c₁ := by
    have hint1 : IntegrableOn (fun u : E3 => ‖u‖⁻¹) (cube 1) volume := by
      have h1 := integrableOn_norm_rpow_closedBall (p := 1) (R := Real.sqrt 3)
        (by norm_num) (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
      refine (h1.mono_set (by simpa using cube_subset_closedBall 1 zero_le_one)).congr_fun
        (fun x _ => by dsimp only; rw [Real.rpow_neg_one]) (cube_measurableSet 1)
    have hpos_int : 0 < ∫ u in cube 1, ‖u‖⁻¹ := by
      have hle : (Real.sqrt 3)⁻¹ * volume.real (cube 1) ≤ ∫ u in cube 1, ‖u‖⁻¹ := by
        have hvol_fin : volume (cube 1) ≠ ⊤ := by
          rw [cube_volume zero_le_one]; exact ENNReal.ofReal_ne_top
        have hconst : (Real.sqrt 3)⁻¹ * volume.real (cube 1) =
            ∫ _ in cube 1, (Real.sqrt 3)⁻¹ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [hconst]
        refine setIntegral_mono_ae_restrict (integrableOn_const hvol_fin) hint1 ?_
        have hnz : ∀ᵐ u : E3 ∂volume, u ≠ 0 := by rw [ae_iff]; simp
        change ∀ᵐ u : E3 ∂(volume.restrict (cube 1)), (Real.sqrt 3)⁻¹ ≤ ‖u‖⁻¹
        rw [ae_restrict_iff' (cube_measurableSet 1)]
        filter_upwards [hnz] with u hu0 huC
        have huB : ‖u‖ ≤ Real.sqrt 3 := by
          have := cube_subset_closedBall 1 zero_le_one huC
          simpa [Metric.mem_closedBall, dist_zero_right] using this
        exact inv_anti₀ (norm_pos_iff.mpr hu0) huB
      have hvol_pos : 0 < volume.real (cube 1) := by
        rw [Measure.real, cube_volume zero_le_one, ENNReal.toReal_ofReal (by positivity)]
        norm_num
      have hsq3 : 0 < (Real.sqrt 3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
      linarith [mul_pos hsq3 hvol_pos]
    exact mul_pos ha₁ hpos_int
  have hA₁_eq : ∀ d : ℝ, 0 < d → d ≤ 1 / 2 → cubeAverage (fun x => k₁ ‖x‖) d = c₁ / d := by
    intro d hd hd_half
    have hsub : cube d ⊆ Metric.ball (0 : E3) 1 := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖x‖ ≤ Real.sqrt 3 * d := by
        simpa [Metric.mem_closedBall, dist_zero_right] using cube_subset_closedBall d hd.le hx
      have hsq3 : Real.sqrt 3 < 2 := by
        have : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      nlinarith
    have hae_cube : ∀ᵐ x ∂(volume.restrict (cube d)), k₁ ‖x‖ = a₁ / ‖x‖ :=
      ae_restrict_of_ae_restrict_of_subset hsub hae₁
    unfold cubeAverage
    rw [setIntegral_congr_ae (cube_measurableSet d) (ae_restrict_iff' (cube_measurableSet d) |>.mp hae_cube)]
    have hscale : (∫ x in cube d, a₁ / ‖x‖) = d ^ 2 * c₁ := by
      have hset : (fun u : E3 => d • u) ⁻¹' cube d = cube 1 := by
        ext u
        simp only [mem_preimage, cube, mem_ofPred_eq, supNorm, PiLp.smul_apply, smul_eq_mul,
          abs_mul, abs_of_nonneg hd.le]
        rw [← mul_max_of_nonneg _ _ hd.le, ← mul_max_of_nonneg _ _ hd.le]
        constructor
        · intro h1; nlinarith
        · intro h1; nlinarith
      have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
      have hcomp := Measure.integral_comp_smul (volume : Measure E3)
        ((cube d).indicator (fun x : E3 => a₁ / ‖x‖)) d
      rw [hdim, smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hd.le 3))] at hcomp
      have h1 : (∫ x in cube d, a₁ / ‖x‖) = d ^ 3 * ∫ u in cube 1, a₁ / (d * ‖u‖) := by
        rw [← integral_indicator (cube_measurableSet d), ← integral_indicator (cube_measurableSet 1)]
        have h2 : (∫ u : E3, (cube d).indicator (fun x => a₁ / ‖x‖) (d • u)) =
            ∫ u : E3, (cube 1).indicator (fun u => a₁ / (d * ‖u‖)) u := by
          congr 1; ext u
          by_cases hu : u ∈ cube 1
          · have hdu : d • u ∈ cube d := by rwa [← hset] at hu
            rw [Set.indicator_of_mem hu, Set.indicator_of_mem hdu, norm_smul, Real.norm_of_nonneg hd.le]
          · have hdu : d • u ∉ cube d := by rwa [← hset] at hu
            rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hdu]
        rw [h2] at hcomp
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hd.ne'), one_mul]
      rw [h1]
      have hpull : (∫ u in cube 1, a₁ / (d * ‖u‖)) = (a₁ / d) * ∫ u in cube 1, ‖u‖⁻¹ := by
        rw [← integral_const_mul]
        congr 1; ext u; ring
      rw [hpull]; dsimp [c₁]; field_simp
    rw [hscale]
    have hd3 : d ^ (-3 : ℝ) * d ^ (2 : ℕ) = d⁻¹ := by
      rw [← Real.rpow_natCast d 2, ← Real.rpow_add hd]
      norm_num
      exact Real.rpow_neg_one d
    calc d ^ (-3 : ℝ) * (d ^ 2 * c₁) = (d ^ (-3 : ℝ) * d ^ 2) * c₁ := by ring
      _ = d⁻¹ * c₁ := by rw [hd3]
      _ = c₁ / d := by rw [div_eq_inv_mul]
  have hpaired₁ : ∀ q₁ q₂ q₃ q₄ : RealTest,
      (∀ x, 0 ≤ q₁ x) → (∀ x, 0 ≤ q₂ x) → (∀ x, 0 ≤ q₃ x) → (∀ x, 0 ≤ q₄ x) →
      let D := (-1 / 2 : ℝ) * fieldFourthCumulant ν₁ q₁ q₂ q₃ q₄
      0 ≤ D ∧ D ≤ fieldCov ν₁ q₁ q₂ * fieldCov ν₁ q₃ q₄ ∧
        D ≤ fieldCov ν₁ q₁ q₃ * fieldCov ν₁ q₂ q₄ ∧
        D ≤ fieldCov ν₁ q₁ q₄ * fieldCov ν₁ q₂ q₃ := by
    intro q₁ q₂ q₃ q₄ h1 h2 h3 h4
    dsimp only [ν₁]
    rw [fieldFourthCumulant_rescaled data.hmean_zero,
      fieldCov_rescaled data.hmean_zero, fieldCov_rescaled data.hmean_zero,
      fieldCov_rescaled data.hmean_zero, fieldCov_rescaled data.hmean_zero,
      fieldCov_rescaled data.hmean_zero, fieldCov_rescaled data.hmean_zero]
    simp only [inv_one, one_pow, one_mul]
    exact data.hpaired_upper _ _ _ _ (dilateTest_nonneg hb₀ h1) (dilateTest_nonneg hb₀ h2)
      (dilateTest_nonneg hb₀ h3) (dilateTest_nonneg hb₀ h4)
  have hlim_lower₁ : ∀ (d : ℝ), 0 < d → d ≤ 1 / 2 →
      ∀ q₁ q₂ q₃ q₄ : RealTest,
        IsProfile q₁ → IsProfile q₂ → IsProfile q₃ → IsProfile q₄ →
        tsupport (q₁ : E3 → ℝ) ⊆ cube d → tsupport (q₂ : E3 → ℝ) ⊆ cube d →
        tsupport (q₃ : E3 → ℝ) ⊆ cube d → tsupport (q₄ : E3 → ℝ) ⊆ cube d →
        data.c_lim * (c₁ / d) ^ 2 ≤ (-1 / 2 : ℝ) * fieldFourthCumulant ν₁ q₁ q₂ q₃ q₄ := by
    intro d hd hd_half q₁ q₂ q₃ q₄ h1 h2 h3 h4 hs1 hs2 hs3 hs4
    dsimp only [ν₁]
    rw [fieldFourthCumulant_rescaled data.hmean_zero]
    simp only [inv_one, one_pow, one_mul]
    have hA_resc : cubeAverage (fun x => k ‖x‖) (b₀ * d) = c₁ / d := by
      have h1 := cubeAverage_rescaled (fun x => k ‖x‖) b₀ hb₀ 1 d hd
      simp only [div_one] at h1
      have hfn : (fun x : E3 => k ‖b₀ • x‖) = fun x => k₁ ‖x‖ := by
        ext x; simp [k₁, norm_smul, Real.norm_of_nonneg hb₀.le]
      rw [hfn, hA₁_eq d hd hd_half] at h1
      exact h1.symm
    rw [← hA_resc]
    exact data.hlim_lower (fun x => k ‖x‖) hrepk (b₀ * d) (mul_pos hb₀ hd)
      (dilateTest b₀ hb₀ q₁) (dilateTest b₀ hb₀ q₂) (dilateTest b₀ hb₀ q₃) (dilateTest b₀ hb₀ q₄)
      (dilateTest_isProfile hb₀ h1) (dilateTest_isProfile hb₀ h2)
      (dilateTest_isProfile hb₀ h3) (dilateTest_isProfile hb₀ h4)
      (dilateTest_tsupport_cube hb₀ hs1) (dilateTest_tsupport_cube hb₀ hs2)
      (dilateTest_tsupport_cube hb₀ hs3) (dilateTest_tsupport_cube hb₀ hs4)
  exact lemma_3_normalized ha₁ hc₁ data.hc_lim hmean₁ hEucl₁ hRP₁ hpow₁ hrep₁ hae₁ hpaired₁ hlim_lower₁

end Phi4Critical.Proofs.Step5Lemma3
end

