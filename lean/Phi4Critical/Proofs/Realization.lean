-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Proofs.Step1Transfer
public import Phi4Critical.Proofs.Minlos
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# A tempered realization before any infinite-volume moment argument

Localize the reference tori by expanding smooth cutoffs. The signed lattice
second moment costs at most a constant times the sixth power of the support
radius. Testing with min(|x|,1) passes the resulting bound through the mesh
limit. The differences of consecutive cutoffs therefore have a summable
bound controlled by a Schwartz seminorm, uniformly up to the radius of each
cutoff. Minlos–Lévy supplies a weak subsequential limit, which has the desired
full-sequence compact-test marginals by [G, §7].
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Proofs.Realization

open Filter MeasureTheory Set Phi4Critical.Model
open Phi4Critical.Proofs.Step1Transfer Phi4Critical.Proofs.LatticeBasics
open scoped Topology BigOperators

private def cost (μ : FieldLaw) (f : RealTest) : ℝ :=
  ∫ ω, clip (ω f) ∂μ.toMeasure

private lemma cost_add (μ : FieldLaw) (f g : RealTest) :
    cost μ (f + g) ≤ cost μ f + cost μ g := by
  have hi (h : RealTest) : Integrable (fun ω : TemperedField => clip (ω h)) μ.toMeasure :=
    clip_integrable (continuous_eval_const h).measurable
  unfold cost
  rw [← integral_add (hi f) (hi g)]
  apply integral_mono (hi _) ((hi f).add (hi g))
  intro ω
  change clip (ω (f + g)) ≤ clip (ω f) + clip (ω g)
  rw [map_add]
  exact clip_triangle _ _

private def readOne : BoundedContinuousFunction (Fin 1 → ℝ) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun v => clip (v 0), clip_continuous.comp (continuous_apply 0)⟩ 1 (by
      intro v w
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      exact abs_sub_le_iff.mpr
        ⟨sub_le_self _ (clip_nonneg _ ) |>.trans (min_le_right _ _),
         sub_le_self _ (clip_nonneg _ ) |>.trans (min_le_right _ _)⟩)

private def scaleSq (a b : ℝ) : ℝ := 8 * 10 ^ 3 * (a * 9 ^ 2 + 18 ^ 3 * b)

private lemma scale_estimate {a b t M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 1 ≤ t) :
    8 * (M ^ 2 * ((2 * (4*t + 1)) ^ 3 *
        (a * (2 * (4*t) + 1) ^ 2 + (2 * (2 * (4*t) + 1)) ^ 3 * b))) ≤
      (Real.sqrt (scaleSq a b) * M * t^3)^2 := by
  have ht0 : 0 ≤ t := by linarith
  have hs : 0 ≤ scaleSq a b := by unfold scaleSq; positivity
  conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt hs]
  have h1 : (2 * (4*t + 1)) ^ 3 ≤ (10*t)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 : (2 * (4*t) + 1) ^ 2 ≤ 9^2 * t^3 := by
    calc
      _ ≤ (9*t)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 2 ≤ (3:ℕ))) (by norm_num)
  have h3 : (2 * (2 * (4*t) + 1)) ^ 3 ≤ (18*t)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ ≤ 8 * (M ^ 2 * ((10*t)^3 * (a * (9^2 * t^3) + (18*t)^3 * b))) := by
      gcongr
    _ = _ := by unfold scaleSq; ring

/-- Only compactly supported smears up to the current cutoff radius are controlled. -/
private def LocalBound (μ : FieldLaw) (C : ℝ) (N : ℕ) : Prop :=
  ∀ (t : ℝ), 1 ≤ t → t ≤ (N : ℝ) + 1 → ∀ (f : RealTest),
    HasCompactSupport (f : E3 → ℝ) → tsupport (f : E3 → ℝ) ⊆ cube (4*t) →
    ∀ M : ℝ, 0 ≤ M → (∀ x, |f x| ≤ M) → cost μ f ≤ C * M * t^3

private lemma large_torus (S : Phi4Data) (hZ : ZhaoInputs S)
    (hH : HuangInputs S) (hG : Goel287Inputs S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ LocalBound (S.torusLaw k S.mu_c) C N := by
  let a := hZ.C_Z / hZ.c_Z
  let b := hZ.C_Z ^ 2 / hZ.c_Z
  have ha : 0 ≤ a := div_nonneg hZ.hC_Z.le hZ.hc_Z.le
  have hb : 0 ≤ b := div_nonneg (sq_nonneg _) hZ.hc_Z.le
  refine ⟨Real.sqrt (scaleSq a b), Real.sqrt_nonneg _, fun N => ?_⟩
  obtain ⟨l₀, htori⟩ := hZ.torus_comp
  obtain ⟨k, hk1, hk2, hk3, hsize⟩ : ∃ k : ℕ, N ≤ k ∧ hG.k_min ≤ k ∧ l₀ + 1 ≤ k ∧
      10 * (8 * ((N : ℝ) + 1) + 1) ≤ (2 : ℝ)^k := by
    exact ((eventually_ge_atTop N).and ((eventually_ge_atTop hG.k_min).and
      ((eventually_ge_atTop (l₀ + 1)).and
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop _)))).exists
  let L := dyadicHalf k
  have hl : l₀ ≤ L := by
    have : k < 2^k := Nat.lt_two_pow_self
    unfold L dyadicHalf
    omega
  obtain ⟨n₀, hn₀⟩ := htori L hl
  refine ⟨k, hk1, ?_⟩
  intro t ht htN f hf hs M hM hm
  have ht0 : 0 < t := by linarith
  have hL : 2 * (4*t) + 1 ≤ (evenSide L : ℝ) / 10 := by
    unfold L
    rw [evenSide_dyadicHalf_real, pow_succ]
    linarith
  have hfL : tsupport (f : E3 → ℝ) ⊆ cube ((evenSide L : ℝ) / 4) := by
    intro x hx
    exact le_trans (show supNorm x ≤ 4*t from hs hx) (by linarith)
  have hlim := gibbs_density_transfer S hG k hk2 1 (fun _ => f) (fun _ => ⟨hf,hfL⟩) readOne
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop n₀] with n hn hn'
  let μ := latticeGibbsMeasure n L S.lam (S.b_c n)
  let X := latticeSmear n L f
  have : IsProbabilityMeasure μ := latticeGibbsMeasure_isProbabilityMeasure _ _ _ _ S.hlam
  have hX : Measurable X := by
    have : Continuous X := by unfold X latticeSmear; fun_prop
    exact this.measurable
  have h2 : Integrable (fun φ => (X φ)^2) μ := by
    simpa [X, latticeSmear] using latticeGibbsMeasure_integrable_smear_prod n L S.lam (S.b_c n)
      S.hlam (fun (_ : Fin 2) u => f (sitePos n L u))
  have hh := lattice_smear_L2p_bound_signed hZ hH hn (R := 4*t) (by linarith)
    hM hL (hn₀ n hn').1 (hn₀ n hn').2.1 1 (fun u => f (sitePos n L u))
    (fun u => hm _) (fun u hu => hs (subset_tsupport _ hu))
  change (∫ φ, clip (X φ) ∂μ) ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  refine (clip_mean_sq hX h2).trans (le_trans ?_ (scale_estimate ha hb ht))
  simpa only [X, μ, a, b, latticeSmear, show 2 * 1 = (2 : ℕ) by decide,
    show 2 + 1 = (3 : ℕ) by decide, show Nat.doubleFactorial (2 - 1) = 1 by decide,
    Nat.cast_one, mul_one, pow_one, show (2:ℝ)^3 = 8 by norm_num] using hh

private def p (d : ℕ) (f : RealTest) : ℝ := SchwartzMap.seminorm ℝ d 0 f

private lemma hp (d : ℕ) (f : RealTest) : 0 ≤ p d f := apply_nonneg _ _

private lemma p_bound (d : ℕ) (f : RealTest) (x : E3) : ‖x‖^d * |f x| ≤ p d f := by
  simpa only [p, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
    SchwartzMap.le_seminorm ℝ d 0 f x

private lemma cut_abs (j : ℕ) (f : RealTest) (x : E3) : |cutTest j f x| ≤ |f x| := by
  rw [cutTest_apply, abs_mul, abs_of_nonneg (stdBump12.nonneg' _)]
  exact mul_le_of_le_one_left (abs_nonneg _) stdBump12.le_one

private lemma shell_bound (j : ℕ) (f : RealTest) (x : E3) :
    |(cutTest (j+1) f - cutTest j f) x| ≤ 2 * p 5 f / ((j : ℝ) + 1)^5 := by
  change |cutTest (j+1) f x - cutTest j f x| ≤ _
  have hp5 := hp 5 f
  by_cases hx : ‖x‖ ≤ (j : ℝ) + 1
  · rw [cutTest_eq_self_of_norm_le (m := j+1) (hx.trans (by push_cast; linarith)),
        cutTest_eq_self_of_norm_le hx, sub_self, abs_zero]
    positivity
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (j : ℝ) + 1) (le_of_not_ge hx) 5
  have htri : |cutTest (j+1) f x - cutTest j f x| ≤ 2 * |f x| := by
    have h := abs_sub_le (cutTest (j+1) f x) 0 (cutTest j f x)
    rw [sub_zero, zero_sub, abs_neg] at h
    linarith [cut_abs j f x, cut_abs (j+1) f x]
  apply htri.trans
  rw [le_div_iff₀ (by positivity)]
  linarith [(mul_le_mul_of_nonneg_right hpow (abs_nonneg (f x))).trans (p_bound 5 f x)]

private lemma shell_support (j : ℕ) (f : RealTest) :
    tsupport (⇑(cutTest (j+1) f - cutTest j f)) ⊆ cube (4*((j : ℝ) + 1)) := by
  refine (tsupport_sub (⇑(cutTest (j+1) f)) (⇑(cutTest j f))).trans ?_
  refine Set.union_subset ?_ ?_
  · exact (cutTest_tsupport_subset (j+1) f).trans
      ((Metric.closedBall_subset_closedBall (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).trans
        (Analysis3D.closedBall_subset_cube _))
  · exact (cutTest_tsupport_subset j f).trans
      ((Metric.closedBall_subset_closedBall (by linarith [Nat.cast_nonneg (α := ℝ) j])).trans
        (Analysis3D.closedBall_subset_cube _))

private lemma shell_series {C P t : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P) (ht : 1 ≤ t) :
    C * (2 * P / t^5) * t^3 ≤ 4*C*P*(1/t - 1/(t+1)) := by
  have ht0 : 0 < t := by linarith
  have h : 1 / t^2 ≤ 2 * (1/t - 1/(t+1)) := by
    field_simp
    linarith
  calc
    _ = 2*C*P * (1/t^2) := by field_simp
    _ ≤ 2*C*P * (2 * (1/t - 1/(t+1))) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private def gauge (C : ℝ) (f : RealTest) : ℝ := C * p 0 f + 4 * C * p 5 f

private lemma cut_bound {N : ℕ} {C : ℝ} {μ : FieldLaw} (hC : 0 ≤ C)
    (h : LocalBound μ C N) (f : RealTest) : cost μ (cutTest N f) ≤ gauge C f := by
  have hall : ∀ j : ℕ, j ≤ N → cost μ (cutTest j f) ≤
      C * p 0 f + 4 * C * p 5 f * (1 - 1 / ((j : ℝ) + 1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hs : tsupport (cutTest 0 f : E3 → ℝ) ⊆ cube (4 * 1) :=
        (cutTest_tsupport_subset 0 f).trans
          ((Metric.closedBall_subset_closedBall (by norm_num)).trans (Analysis3D.closedBall_subset_cube _))
      have h0 := h 1 le_rfl (by simp) _ (cutTest_hasCompactSupport 0 f) hs _ (hp 0 f)
        (fun x => (cut_abs 0 f x).trans (by simpa using p_bound 0 f x))
      simpa using h0
    | succ j ih =>
      intro hj
      have hjN : j ≤ N := Nat.le_of_succ_le hj
      have ht : 1 ≤ (j : ℝ) + 1 := by simp
      let δ := cutTest (j+1) f - cutTest j f
      have hc : HasCompactSupport (δ : E3 → ℝ) :=
        (cutTest_hasCompactSupport (j+1) f).sub (cutTest_hasCompactSupport j f)
      have hp5 := hp 5 f
      have hδ := h _ ht (by exact_mod_cast Nat.add_le_add_right hjN 1)
        δ hc (shell_support j f) _ (by positivity) (shell_bound j f)
      have hδ' := hδ.trans (shell_series hC hp5 ht)
      have hadd := cost_add μ δ (cutTest j f)
      rw [show δ + cutTest j f = cutTest (j+1) f from sub_add_cancel _ _] at hadd
      push_cast
      linarith only [hadd, ih hjN, hδ']
  have hp5 := hp 5 f
  unfold gauge
  apply (hall N le_rfl).trans
  exact add_le_add_right (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))) _


private def window (N : ℕ) : TemperedField →L[ℝ] TemperedField :=
  dualPrecomp (SchwartzMap.smulLeftCLM ℝ
    (fun x : E3 => stdBump12Test ((((N : ℝ) + 1)⁻¹) • x)))

private lemma window_apply (N : ℕ) (ω : TemperedField) (f : RealTest) :
    window N ω f = ω (cutTest N f) := rfl

private lemma cut_eventually (f : RealTest) (hf : HasCompactSupport (f : E3 → ℝ)) :
    ∀ᶠ N : ℕ in atTop, cutTest N f = f := by
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_closedBall (0 : E3)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop r] with N hN
  ext x
  by_cases hx : f x = 0
  · rw [cutTest_apply, hx, mul_zero]
  · have hb := hr (subset_tsupport _ hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    exact cutTest_eq_self_of_norm_le (by linarith)

private lemma gauge_cont (C : ℝ) : Continuous (gauge C) := by
  have h (d : ℕ) : Continuous (p d) := SchwartzMap.continuous_seminorm (𝕜 := ℝ) d 0
  exact (continuous_const.mul (h 0)).add (continuous_const.mul (h 5))

/-- Construct a Borel law on the strong Schwartz dual with the prescribed
critical marginals. Only the local limits, never a prior global version, enter. -/
theorem exists_critical (S : Phi4Data) (hZ : ZhaoInputs S) (hH : HuangInputs S)
    (hG : Goel287Inputs S) (hStd : StandardAnalysisInputs.{0}) :
    ∃ P : FieldLaw, IsCriticalLaw S P := by
  obtain ⟨C, hC, hlarge⟩ := large_torus S hZ hH hG
  choose k hk hbound using hlarge
  let μ (N : ℕ) := S.torusLaw (k N) S.mu_c
  let ν (N : ℕ) : FieldLaw := (μ N).map (window N)
  have hu : ∀ N f, ∫ ω, min |ω f| (1 : ℝ) ∂(ν N).toMeasure ≤ gauge C f := by
    intro N f
    have hc : Continuous (fun ω : TemperedField => clip (ω f)) :=
      clip_continuous.comp (continuous_eval_const f)
    change (∫ ω, clip (ω f) ∂((μ N).toMeasure.map (window N))) ≤ _
    rw [integral_map (window N).continuous.measurable.aemeasurable hc.aestronglyMeasurable]
    exact cut_bound hC (hbound N) f
  have hg0 : gauge C 0 = 0 := by simp [gauge, p]
  obtain ⟨u, P, hu_mono, hu_lim⟩ :=
    (hStd.minlos_levy ν (gauge C) (gauge_cont C).continuousAt hg0 hu).2 id
  refine ⟨P, ?_⟩
  intro d f hf Φ
  obtain ⟨a, ha⟩ := hG.volume_converges d f hf Φ
  let ev : C(TemperedField, Fin d → ℝ) :=
    ⟨fun ω i => ω (f i), continuous_pi fun i => continuous_eval_const (f i)⟩
  have hsub : Tendsto (fun j => ∫ ω, Φ (ev ω) ∂(ν (u j)).toMeasure)
      atTop (𝓝 (∫ ω, Φ (ev ω) ∂P.toMeasure)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hu_lim) (Φ.compContinuous ev)
  have hk_lim : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hsub' : Tendsto (fun j => ∫ ω, Φ (ev ω) ∂(ν (u j)).toMeasure) atTop (𝓝 a) := by
    refine (ha.comp (hk_lim.comp hu_mono.tendsto_atTop)).congr' ?_
    have hcommon : ∀ᶠ N : ℕ in atTop, ∀ i, cutTest N (f i) = f i :=
      eventually_all.mpr fun i => cut_eventually _ (hf i)
    filter_upwards [hu_mono.tendsto_atTop.eventually hcommon] with j hj
    change (∫ ω, Φ (ev ω) ∂(μ (u j)).toMeasure) =
      ∫ ω, Φ (ev ω) ∂((μ (u j)).toMeasure.map (window (u j)))
    have hce : Continuous (fun ω => Φ (ev ω)) := Φ.continuous.comp ev.continuous
    rw [integral_map (window (u j)).continuous.measurable.aemeasurable hce.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => congrArg Φ ?_)
    funext i
    change ω (f i) = ω (cutTest (u j) (f i))
    rw [hj i]
  have heq := tendsto_nhds_unique hsub' hsub
  exact heq ▸ ha

end Phi4Critical.Proofs.Realization
end
