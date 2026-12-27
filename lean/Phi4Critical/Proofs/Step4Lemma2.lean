-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
public import Phi4Critical.Proofs.Analysis3D
public import Phi4Critical.Proofs.LatticeBasics
public import Phi4Critical.Proofs.Step1Transfer
public import Phi4Critical.Proofs.Step3Tightness
public import Phi4Critical.Witness
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Basic

/-!
# Step 4 (Section 4): Lemma 2 (Euclidean invariance & reflection positivity) and `H_B(t)` monotonicity

Proves:
1. `lemma_2_proved`: proves `Lemma2Conclusion S` (conditional-kernel continuation in complex
   mass `z` via Mathlib's identity theorem -> Euclidean invariance of `criticalLaw`; opposite-layer
   lattice reflection positivity -> all-plane reflection positivity of `criticalLaw`; passage of
   both properties to every accumulation law `ν` of `X_R / √A(R)`).
2. `exists_radial_cov_density`: any Euclidean-invariant `ν` with `RepresentsCovDensity ν G_ν`
   admits a radial version `k : ℝ → ℝ` with `RepresentsCovDensity ν (fun x => k ‖x‖)`.
3. `transverse_gaussian_monotonicity`: for any Euclidean-invariant, reflection-positive
   accumulation law `ν` with radial displacement density `k(|x|)` (`∫_{Q_1} k(|x|) dx = 1`,
   `k(t) ≤ C t^{-3/2}` on `(0, 1]`, `k(t) ≤ C / t` on `[1, ∞)`):
   - `1 / 4 ≤ ∫ x in cube (1 / 2), k ‖x‖`, and
   - equality `∫ x in cube (1 / 2), k ‖x‖ = 1 / 4` implies
     `∃ a₀ > 0, ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), k t = a₀ / t`.
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Proofs.Step4Lemma2

open Filter MeasureTheory Set Phi4Critical.Model
open Phi4Critical.Proofs.Analysis3D Phi4Critical.Proofs.LatticeBasics
open Phi4Critical.Proofs.Step1Transfer Phi4Critical.Proofs.Step3Tightness
open Phi4Critical.Witness
open scoped Topology BigOperators NNReal BoundedContinuousFunction

/-! ### 1. Elementary geometry of Euclidean motions and reflections -/

private lemma exists_rot_map_unit {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ Q : E3 ≃ₗᵢ[ℝ] E3, Q u = v := by
  by_cases huv : u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ E3, huv⟩
  · have hne : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hnorm_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr hne
    let w : E3 := ‖u - v‖⁻¹ • (u - v)
    have hw : ‖w‖ = 1 := by
      simp [w, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        inv_mul_cancel₀ hnorm_pos.ne']
    refine ⟨reflectLinear w, ?_⟩
    rw [reflectLinear_apply hw u]
    have hsq : ‖u - v‖ ^ 2 = 2 * inner ℝ u (u - v) := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hu, hv]
      ring
    have hcoeff : 2 * inner ℝ u w = ‖u - v‖ := by
      dsimp [w]
      rw [inner_smul_right]
      have : 2 * (‖u - v‖⁻¹ * inner ℝ u (u - v)) = ‖u - v‖⁻¹ * (2 * inner ℝ u (u - v)) := by ring
      rw [this, ← hsq, sq, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
    rw [hcoeff]
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    abel

private lemma euclideanMotion_symm_apply (T : EuclideanMotion) (x : E3) :
    T.apply (T.symm.apply x) = x := by
  simp [EuclideanMotion.apply, EuclideanMotion.symm, map_add, map_neg]

private lemma euclideanMotion_apply_symm (T : EuclideanMotion) (x : E3) :
    T.symm.apply (T.apply x) = x := by
  simp [EuclideanMotion.apply, EuclideanMotion.symm, map_add, map_neg]

private lemma euclideanMotion_symm_symm (T : EuclideanMotion) : T.symm.symm = T := by
  cases T with
  | mk rot shift =>
    simp [EuclideanMotion.symm]

private lemma motionFieldMap_comp_symm (T : EuclideanMotion) (ξ : TemperedField) :
    motionFieldMap T.symm (motionFieldMap T ξ) = ξ := by
  simpa [euclideanMotion_symm_symm] using motionFieldMap_symm_cancel T.symm ξ

private lemma motionFieldMap_apply (T : EuclideanMotion) (ξ : TemperedField) (f : RealTest) :
    motionFieldMap T ξ f = ξ (motionTest T.symm f) :=
  rfl

private lemma planeReflection_symm_apply {x₀ v : E3} (hv : ‖v‖ = 1) (x : E3) :
    (planeReflection x₀ v).apply x = x - (2 * inner ℝ (x - x₀) v) • v := by
  simp only [planeReflection, EuclideanMotion.apply, reflectLinear_apply hv, inner_sub_left]
  rw [mul_sub, sub_smul]
  abel

private lemma planeReflection_invol {x₀ v : E3} (hv : ‖v‖ = 1) (x : E3) :
    (planeReflection x₀ v).apply ((planeReflection x₀ v).apply x) = x := by
  rw [planeReflection_symm_apply hv, planeReflection_symm_apply hv]
  have h1 : inner ℝ (x - (2 * inner ℝ (x - x₀) v) • v - x₀) v = -inner ℝ (x - x₀) v := by
    have : x - (2 * inner ℝ (x - x₀) v) • v - x₀ = (x - x₀) - (2 * inner ℝ (x - x₀) v) • v := by
      abel
    rw [this, inner_sub_left, inner_smul_left]
    simp [real_inner_self_eq_norm_sq, hv]
    ring
  rw [h1]
  module

private lemma planeReflection_symm_eq_apply {x₀ v : E3} (hv : ‖v‖ = 1) (x : E3) :
    (planeReflection x₀ v).symm.apply x = (planeReflection x₀ v).apply x := by
  have := euclideanMotion_apply_symm (planeReflection x₀ v) ((planeReflection x₀ v).apply x)
  rw [planeReflection_invol hv] at this
  exact this

/-! ### 2. Separability of `RealTest` and uniqueness of tight weak limits on `FieldLaw` -/

/-- `RealTest = SchwartzMap E3 ℝ` is separable (via compactly supported subspaces `S_M`
embedding into countable products of `C(closedBall 0 M, ℝ)`). -/
private lemma exists_countable_dense_realTest : ∃ seq : ℕ → RealTest, DenseRange seq := by
  -- For each M : ℕ, S_M = {f : RealTest | tsupport f ⊆ closedBall 0 M} is second-countable
  have hsep_M : ∀ M : ℕ, ∃ D : Set RealTest, D.Countable ∧
      {f : RealTest | tsupport (f : E3 → ℝ) ⊆ Metric.closedBall (0 : E3) M} ⊆ closure D := by
    intro M
    let S_M : Set RealTest :=
      {f : RealTest | tsupport (f : E3 → ℝ) ⊆ Metric.closedBall (0 : E3) M}
    let B : Type := Metric.closedBall (0 : E3) (M : ℝ)
    let eB := EuclideanSpace.basisFun (Fin 3) ℝ
    let Y : Type := (n : ℕ) → (Fin n → Fin 3) → C(B, ℝ)
    let Ψ : S_M → Y := fun f n α =>
      ⟨fun x => iteratedFDeriv ℝ n (f.1 : E3 → ℝ) x.1 (fun i => eB (α i)),
       (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E3) ℝ (fun i => eB (α i))).continuous.comp
         (((f.1.smooth n).continuous_iteratedFDeriv le_rfl).comp continuous_subtypeVal)⟩
    have hΨ_ind : Topology.IsInducing Ψ := by
      rw [Topology.isInducing_iff_nhds]
      intro f
      ext U
      rw [Filter.mem_comap]
      constructor
      · intro hU
        rw [nhds_induced, Filter.mem_comap] at hU
        obtain ⟨V, hV, hVU⟩ := hU
        rw [(schwartz_withSeminorms ℝ E3 ℝ).mem_nhds_iff] at hV
        obtain ⟨s, ε, hε, hball⟩ := hV
        -- On S_M, seminorm (k, n) is controlled by (M^k * 3^n) * max_α ‖(Ψ g n α) - (Ψ f n α)‖
        let Kmax : ℕ := s.sup Prod.fst
        let Nmax : ℕ := s.sup Prod.snd
        let C0 : ℝ := ((max (M : ℝ) 1) ^ Kmax) * ((3 : ℝ) ^ Nmax) + 1
        have hC0 : 0 < C0 := by positivity
        let δ : ℝ := ε / C0
        have hδ : 0 < δ := div_pos hε hC0
        let W : Set Y :=
          ⋂ (p ∈ s), ⋂ (α : Fin p.2 → Fin 3),
            {y : Y | dist (y p.2 α) (Ψ f p.2 α) < δ}
        have hW_nhds : W ∈ 𝓝 (Ψ f) := by
          refine Filter.biInter_mem s.finite_toSet |>.mpr fun p _ =>
            Filter.iInter_mem.mpr fun α => ?_
          have hcont : Continuous (fun y : Y => y p.2 α) :=
            (continuous_apply α).comp (continuous_apply p.2)
          exact hcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (Ψ f p.2 α) hδ)
        refine ⟨W, hW_nhds, fun g hg => hVU (hball ?_)⟩
        change (s.sup (schwartzSeminormFamily ℝ E3 ℝ)) (g.1 - f.1) < ε
        have hle_half : (s.sup (schwartzSeminormFamily ℝ E3 ℝ)) (g.1 - f.1) ≤
            ((max (M : ℝ) 1) ^ Kmax * (3 : ℝ) ^ Nmax) * δ := by
          refine Seminorm.finset_sup_apply_le (by positivity) fun p hp => ?_
          have hkp : p.1 ≤ Kmax := Finset.le_sup (f := Prod.fst) hp
          have hnp : p.2 ≤ Nmax := Finset.le_sup (f := Prod.snd) hp
          have hdist : ∀ α : Fin p.2 → Fin 3, dist (Ψ g p.2 α) (Ψ f p.2 α) < δ := fun α => by
            have := mem_iInter.mp (mem_iInter₂.mp hg p hp) α
            exact this
          refine SchwartzMap.seminorm_le_bound ℝ p.1 p.2 (g.1 - f.1) (by positivity) fun x => ?_
          by_cases hx : x ∈ Metric.closedBall (0 : E3) (M : ℝ)
          · have hnorm_x : ‖x‖ ≤ max (M : ℝ) 1 := by
              rw [Metric.mem_closedBall, dist_zero_right] at hx
              exact hx.trans (le_max_left _ _)
            have hx_pow : ‖x‖ ^ p.1 ≤ (max (M : ℝ) 1) ^ Kmax :=
              (pow_le_pow_left₀ (norm_nonneg x) hnorm_x p.1).trans
                (pow_le_pow_right₀ (le_max_right _ _) hkp)
            have hml : ‖iteratedFDeriv ℝ p.2 ((g.1 - f.1 : RealTest) : E3 → ℝ) x‖ ≤
                (3 : ℝ) ^ p.2 * δ := by
              refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
              have hexp : ∀ i : Fin p.2, m i = ∑ j : Fin 3, (m i j) • eB j := fun i => by
                simpa [eB] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (m i) |>.symm
              have hL_eq : iteratedFDeriv ℝ p.2 ((g.1 - f.1 : RealTest) : E3 → ℝ) x m =
                  ∑ α : Fin p.2 → Fin 3, (∏ i : Fin p.2, m i (α i)) *
                    iteratedFDeriv ℝ p.2 ((g.1 - f.1 : RealTest) : E3 → ℝ) x (fun i => eB (α i)) := by
                conv_lhs => rw [show m = fun i => ∑ j : Fin 3, (m i j) • eB j from funext hexp]
                rw [ContinuousMultilinearMap.map_sum_finset]
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
              rw [hL_eq]
              calc ‖∑ α : Fin p.2 → Fin 3, (∏ i : Fin p.2, m i (α i)) *
                      iteratedFDeriv ℝ p.2 ((g.1 - f.1 : RealTest) : E3 → ℝ) x (fun i => eB (α i))‖
                  ≤ ∑ α : Fin p.2 → Fin 3, ‖(∏ i : Fin p.2, m i (α i)) *
                      iteratedFDeriv ℝ p.2 ((g.1 - f.1 : RealTest) : E3 → ℝ) x (fun i => eB (α i))‖ :=
                    norm_sum_le _ _
                _ ≤ ∑ _α : Fin p.2 → Fin 3, (∏ i : Fin p.2, ‖m i‖) * δ := by
                    refine Finset.sum_le_sum fun α _ => ?_
                    rw [norm_mul, norm_prod]
                    refine mul_le_mul ?_ ?_ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                    · have hprod_le : ∏ i : Fin p.2, ‖m i (α i)‖ ≤ ∏ i : Fin p.2, ‖m i‖ := by
                        have hle_i : ∀ i : Fin p.2, ‖m i (α i)‖ ≤ ‖m i‖ :=
                          fun i => by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (m i) (α i)
                        induction (Finset.univ : Finset (Fin p.2)) using Finset.induction_on with
                        | empty => simp
                        | insert a s ha ih =>
                          rw [Finset.prod_insert ha, Finset.prod_insert ha]
                          exact mul_le_mul (hle_i a) ih
                            (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
                      exact hprod_le
                    · have hsub_fderiv :
                          iteratedFDeriv ℝ p.2 ((g.1 - f.1 : RealTest) : E3 → ℝ) x (fun i => eB (α i)) =
                          (Ψ g p.2 α) ⟨x, hx⟩ - (Ψ f p.2 α) ⟨x, hx⟩ := by
                        have hgf : ((g.1 - f.1 : RealTest) : E3 → ℝ) = (g.1 : E3 → ℝ) - (f.1 : E3 → ℝ) := rfl
                        rw [hgf, iteratedFDeriv_sub (g.1.smooth p.2) (f.1.smooth p.2)]
                        rfl
                      rw [hsub_fderiv, Real.norm_eq_abs, ← Real.dist_eq]
                      exact (ContinuousMap.dist_apply_le_dist ⟨x, hx⟩).trans (hdist α).le
                _ = (Fintype.card (Fin p.2 → Fin 3) : ℝ) * ((∏ i : Fin p.2, ‖m i‖) * δ) := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                _ = (3 : ℝ) ^ p.2 * δ * ∏ i : Fin p.2, ‖m i‖ := by
                    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
                    ring
            have h3p : (3 : ℝ) ^ p.2 ≤ (3 : ℝ) ^ Nmax :=
              pow_le_pow_right₀ (by norm_num) hnp
            calc ‖x‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 ((g.1 - f.1 : RealTest) : E3 → ℝ) x‖
                ≤ (max (M : ℝ) 1) ^ Kmax * ((3 : ℝ) ^ p.2 * δ) :=
                  mul_le_mul hx_pow hml (norm_nonneg _) (by positivity)
              _ ≤ (max (M : ℝ) 1) ^ Kmax * ((3 : ℝ) ^ Nmax * δ) := by gcongr
              _ = ((max (M : ℝ) 1) ^ Kmax * (3 : ℝ) ^ Nmax) * δ := by ring
          · have hopen : IsOpen (Metric.closedBall (0 : E3) (M : ℝ))ᶜ :=
              Metric.isClosed_closedBall.isOpen_compl
            have hzero_nhds : Filter.EventuallyEq (𝓝 x) ((g.1 - f.1 : RealTest) : E3 → ℝ) 0 := by
              filter_upwards [hopen.mem_nhds hx] with y hy
              have hg0 : (g.1 : E3 → ℝ) y = 0 := by
                by_contra hne; exact hy (g.2 (subset_tsupport _ hne))
              have hf0 : (f.1 : E3 → ℝ) y = 0 := by
                by_contra hne; exact hy (f.2 (subset_tsupport _ hne))
              change g.1 y - f.1 y = 0
              linarith
            have hzero_fderiv : iteratedFDeriv ℝ p.2 ((g.1 - f.1 : RealTest) : E3 → ℝ) x = 0 := by
              have h1 := Filter.EventuallyEq.iteratedFDerivWithin (𝕜 := ℝ) (s := univ)
                (by simpa [nhdsWithin_univ] using hzero_nhds) p.2
              have h2 := h1.self_of_nhdsWithin (mem_univ x)
              rw [iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h2
              change iteratedFDeriv ℝ p.2 ((g.1 : E3 → ℝ) - (f.1 : E3 → ℝ)) x = 0
              rw [h2]
              change iteratedFDeriv ℝ p.2 (fun _ : E3 => (0 : ℝ)) x = 0
              cases p.2 with
              | zero => ext m; simp
              | succ k =>
                have hconst : iteratedFDeriv ℝ (k + 1) (fun _ : E3 => (0 : ℝ)) = 0 :=
                  iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : ℝ)
                exact congr_fun hconst x
            rw [hzero_fderiv]
            simp only [norm_zero, mul_zero]
            positivity
        refine lt_of_le_of_lt hle_half ?_
        dsimp [δ, C0]
        rw [mul_div_assoc', div_lt_iff₀ hC0]
        nlinarith
      · rintro ⟨W, hW, hWU⟩
        have hΨ_cont : Continuous Ψ := by
          refine continuous_pi fun n => continuous_pi fun α => continuous_iff_continuousAt.mpr fun g => ?_
          change Tendsto (fun h : S_M => Ψ h n α) (𝓝 g) (𝓝 (Ψ g n α))
          rw [Metric.tendsto_nhds]
          intro ε hε
          have hsem_cont : Continuous (fun h : S_M =>
              schwartzSeminormFamily ℝ E3 ℝ (0, n) (h.1 - g.1)) :=
            ((schwartz_withSeminorms ℝ E3 ℝ).continuous_seminorm (0, n)).comp
              (continuous_subtype_val.sub continuous_const)
          have hmem : {h : S_M | schwartzSeminormFamily ℝ E3 ℝ (0, n) (h.1 - g.1) < ε} ∈ 𝓝 g :=
            hsem_cont.continuousAt.preimage_mem_nhds (by
              have h0 : schwartzSeminormFamily ℝ E3 ℝ (0, n) (g.1 - g.1) = 0 := by
                rw [sub_self, map_zero]
              show Iio ε ∈ 𝓝 (schwartzSeminormFamily ℝ E3 ℝ (0, n) (g.1 - g.1))
              rw [h0]; exact Iio_mem_nhds hε)
          filter_upwards [hmem] with h hh
          have hle_dist : dist (Ψ h n α) (Ψ g n α) ≤
              schwartzSeminormFamily ℝ E3 ℝ (0, n) (h.1 - g.1) := by
            rw [ContinuousMap.dist_le (apply_nonneg _ _)]
            intro x
            rw [Real.dist_eq]
            have hsub : (Ψ h n α) x - (Ψ g n α) x =
                iteratedFDeriv ℝ n ((h.1 - g.1 : RealTest) : E3 → ℝ) x.1 (fun i => eB (α i)) := by
              have hhg : ((h.1 - g.1 : RealTest) : E3 → ℝ) = (h.1 : E3 → ℝ) - (g.1 : E3 → ℝ) := rfl
              rw [hhg, iteratedFDeriv_sub (h.1.smooth n) (g.1.smooth n)]
              rfl
            rw [hsub]
            have hle1 := ContinuousMultilinearMap.le_opNorm
              (iteratedFDeriv ℝ n ((h.1 - g.1 : RealTest) : E3 → ℝ) x.1) (fun i => eB (α i))
            have hprod1 : ∏ i : Fin n, ‖eB (α i)‖ = 1 :=
              Finset.prod_eq_one fun i _ => (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 (α i)
            rw [hprod1, mul_one] at hle1
            have hle2 := SchwartzMap.le_seminorm ℝ 0 n (h.1 - g.1) x.1
            simp only [pow_zero, one_mul] at hle2
            exact hle1.trans hle2
          exact lt_of_le_of_lt hle_dist hh
        exact Filter.mem_of_superset (hΨ_cont.continuousAt.preimage_mem_nhds hW) hWU
    -- Actually prove continuity of Ψ cleanly outside Metric.continuous_iff (S_M is not MetricSpace)
    haveI : SecondCountableTopology Y := inferInstance
    haveI : SecondCountableTopology S_M := hΨ_ind.secondCountableTopology
    haveI : TopologicalSpace.SeparableSpace S_M := inferInstance
    obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense S_M
    refine ⟨Subtype.val '' D₀, hD₀_cnt.image _, fun f hf => ?_⟩
    have hmem : (⟨f, hf⟩ : S_M) ∈ closure D₀ := hD₀_dense ⟨f, hf⟩
    exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨f, hf⟩, hmem, rfl⟩
  choose D hD_cnt hD_sub using hsep_M
  let D_all : Set RealTest := ⋃ M : ℕ, D M
  have hD_all_cnt : D_all.Countable := Set.countable_iUnion hD_cnt
  have hD_all_dense : Dense D_all := by
    intro f
    have hf_cl : f ∈ closure {g : RealTest | HasCompactSupport (g : E3 → ℝ)} :=
      SchwartzMap.dense_hasCompactSupport f
    have hsub : {g : RealTest | HasCompactSupport (g : E3 → ℝ)} ⊆ closure D_all := by
      intro g hg
      obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_closedBall (0 : E3)
      obtain ⟨M, hM⟩ := exists_nat_ge R
      have hgM : tsupport (g : E3 → ℝ) ⊆ Metric.closedBall (0 : E3) M :=
        hR.trans (Metric.closedBall_subset_closedBall hM)
      exact closure_mono (subset_iUnion D M) (hD_sub M hgM)
    exact closure_minimal hsub isClosed_closure hf_cl
  have hne : D_all.Nonempty := hD_all_dense.nonempty
  obtain ⟨seq, hseq_range⟩ := hD_all_cnt.exists_eq_range hne
  exact ⟨seq, by unfold DenseRange; rw [← hseq_range]; exact hD_all_dense⟩

/-- Continuous injection `TemperedField → (ℕ → ℝ)` induced by a countable dense sequence
in `RealTest`. -/
private lemma exists_continuous_injective_to_pi_nat :
    ∃ ι : TemperedField → (ℕ → ℝ), Continuous ι ∧ Function.Injective ι := by
  obtain ⟨seq, hdense⟩ := exists_countable_dense_realTest
  refine ⟨fun ξ n => ξ (seq n), continuous_pi fun n => continuous_eval_field (seq n), ?_⟩
  intro ξ η h
  ext f
  have hEq_on : Set.EqOn (ξ : RealTest → ℝ) (η : RealTest → ℝ) (Set.range seq) := by
    rintro _ ⟨n, rfl⟩
    exact congr_fun h n
  exact (hEq_on.closure ξ.continuous η.continuous) (hdense f)

/-- Every compact set `K ⊆ TemperedField` admits a bounded continuous approximating sequence
`Φ_m : TemperedField →ᵇ ℝ≥0` (`Φ_m ≤ 1`, `Φ_m = 1` on `K`, `Φ_m → 1_K` pointwise). -/
private lemma exists_outer_approx_compact (K : Set TemperedField) (hK : IsCompact K) :
    ∃ Φ : ℕ → (TemperedField →ᵇ ℝ≥0),
      (∀ m ξ, Φ m ξ ≤ 1) ∧
      (∀ m ξ, ξ ∈ K → Φ m ξ = 1) ∧
      ∀ ξ, Tendsto (fun m => Φ m ξ) atTop (𝓝 (K.indicator (fun _ => (1 : ℝ≥0)) ξ)) := by
  obtain ⟨ι, hι_cont, hι_inj⟩ := exists_continuous_injective_to_pi_nat
  have hK_img : IsClosed (ι '' K) := (hK.image hι_cont).isClosed
  have hpre : ι ⁻¹' (ι '' K) = K := Set.preimage_image_eq K hι_inj
  haveI : HasOuterApproxClosed (ℕ → ℝ) := inferInstance
  refine ⟨fun m => (hK_img.apprSeq m).compContinuous ⟨ι, hι_cont⟩, ?_, ?_, ?_⟩
  · intro m ξ
    exact HasOuterApproxClosed.apprSeq_apply_le_one hK_img m (ι ξ)
  · intro m ξ hξ
    exact HasOuterApproxClosed.apprSeq_apply_eq_one hK_img m ⟨ξ, hξ, rfl⟩
  · intro ξ
    have ht := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hK_img)) (ι ξ)
    have hind : (ι '' K).indicator (fun _ => (1 : ℝ≥0)) (ι ξ) =
        K.indicator (fun _ => (1 : ℝ≥0)) ξ := by
      by_cases hξ : ξ ∈ K
      · simp [hξ, mem_image_of_mem ι hξ]
      · have hnot : ι ξ ∉ ι '' K := by
          rintro ⟨η, hη, heq⟩; exact hξ (hι_inj heq ▸ hη)
        simp [hξ, hnot]
    simpa only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, hind] using ht

/-- If a tight sequence `μ_j` of Euclidean-invariant laws converges weakly to `ν` in `FieldLaw`,
then `pushforwardMotion T ν = ν` (does not need `T2Space FieldLaw`). -/
private lemma pushforwardMotion_eq_of_tight_tendsto
    {μ : ℕ → FieldLaw} {ν : FieldLaw} {T : EuclideanMotion}
    (htight : IsTightMeasureSet (Set.range (fun j => (μ j : Measure TemperedField))))
    (hlim : Tendsto μ atTop (𝓝 ν))
    (hinv : ∀ j, pushforwardMotion T (μ j) = μ j) :
    pushforwardMotion T ν = ν := by
  have hT_cont : Continuous (motionFieldMap T) := (motionFieldMap T).continuous
  have hT_meas : Measurable (motionFieldMap T) := hT_cont.measurable
  -- Helper: pushforwardMotion T ν and ν agree on every bounded continuous function ℝ≥0
  have hlint_eq_bcf : ∀ Φ : TemperedField →ᵇ ℝ≥0,
      ∫⁻ ξ, Φ ξ ∂(pushforwardMotion T ν).toMeasure = ∫⁻ ξ, Φ ξ ∂ν.toMeasure := by
    intro Φ
    let Φ_T : TemperedField →ᵇ ℝ≥0 := Φ.compContinuous ⟨motionFieldMap T, hT_cont⟩
    have h1 : Tendsto (fun j => ∫⁻ ξ, Φ_T ξ ∂(μ j).toMeasure) atTop
        (𝓝 (∫⁻ ξ, Φ_T ξ ∂ν.toMeasure)) :=
      (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlim) Φ_T
    have h2 : Tendsto (fun j => ∫⁻ ξ, Φ ξ ∂(μ j).toMeasure) atTop
        (𝓝 (∫⁻ ξ, Φ ξ ∂ν.toMeasure)) :=
      (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlim) Φ
    have hsame : ∀ j, ∫⁻ ξ, Φ_T ξ ∂(μ j).toMeasure = ∫⁻ ξ, Φ ξ ∂(μ j).toMeasure := fun j => by
      have hmap : ∫⁻ ξ, (Φ ξ : ENNReal) ∂(pushforwardMotion T (μ j)).toMeasure =
          ∫⁻ ξ, (Φ_T ξ : ENNReal) ∂(μ j).toMeasure := by
        change ∫⁻ ξ, (Φ ξ : ENNReal) ∂((μ j).toMeasure.map (motionFieldMap T)) = _
        exact lintegral_map (f := fun ξ => (Φ ξ : ENNReal))
          (ENNReal.continuous_coe.measurable.comp Φ.continuous.measurable) hT_meas
      rw [← hmap, hinv j]
    simp_rw [hsame] at h1
    have hlhs : ∫⁻ ξ, (Φ ξ : ENNReal) ∂(pushforwardMotion T ν).toMeasure =
        ∫⁻ ξ, (Φ_T ξ : ENNReal) ∂ν.toMeasure := by
      change ∫⁻ ξ, (Φ ξ : ENNReal) ∂(ν.toMeasure.map (motionFieldMap T)) = _
      exact lintegral_map (f := fun ξ => (Φ ξ : ENNReal))
        (ENNReal.continuous_coe.measurable.comp Φ.continuous.measurable) hT_meas
    rw [hlhs]
    exact tendsto_nhds_unique h1 h2
  -- Step 1: Agreement on every compact set K ⊆ TemperedField
  have hcompact_eq : ∀ K : Set TemperedField, IsCompact K →
      (pushforwardMotion T ν).toMeasure K = ν.toMeasure K := by
    intro K hK
    obtain ⟨Φ, hle1, _, htend⟩ := exists_outer_approx_compact K hK
    have hlim_of : ∀ (ρ : FieldLaw),
        Tendsto (fun m => ∫⁻ ξ, (Φ m ξ : ENNReal) ∂ρ.toMeasure) atTop (𝓝 (ρ.toMeasure K)) := by
      intro ρ
      have hdom := tendsto_lintegral_of_dominated_convergence (μ := ρ.toMeasure)
        (F := fun m ξ => (Φ m ξ : ENNReal))
        (f := fun ξ => K.indicator (fun _ => (1 : ENNReal)) ξ)
        (fun _ => (1 : ENNReal))
        (fun m => (ENNReal.continuous_coe.comp (Φ m).continuous).measurable)
        (fun m => Eventually.of_forall fun ξ => ENNReal.coe_le_one_iff.mpr (hle1 m ξ))
        (by rw [lintegral_const, one_mul]; exact measure_ne_top ρ.toMeasure univ)
        (Eventually.of_forall fun ξ => by
          by_cases hξ : ξ ∈ K <;>
            simpa [hξ, Function.comp_def] using
              ENNReal.continuous_coe.continuousAt.tendsto.comp (htend ξ))
      have hind : ∫⁻ ξ, K.indicator (fun _ => (1 : ENNReal)) ξ ∂ρ.toMeasure = ρ.toMeasure K := by
        rw [lintegral_indicator hK.measurableSet]; simp
      rwa [hind] at hdom
    have h1 := hlim_of (pushforwardMotion T ν)
    have h2 := hlim_of ν
    simp_rw [hlint_eq_bcf] at h1
    exact tendsto_nhds_unique h1 h2
  -- Step 2: Construct increasing compact exhaustion L_n with ν(L_nᶜ) ≤ 1/(n+1)
  have hex_K : ∀ n : ℕ, ∃ K : Set TemperedField, IsCompact K ∧
      ν.toMeasure Kᶜ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
    have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨K, hK, hK_le⟩ := htight (ENNReal.ofReal (1 / ((n : ℝ) + 1))) hpos
    refine ⟨K, hK, ?_⟩
    obtain ⟨Φ, hle1, heq1, htend⟩ := exists_outer_approx_compact K hK
    have hlim_ν : Tendsto (fun m => ∫⁻ ξ, (Φ m ξ : ENNReal) ∂ν.toMeasure) atTop
        (𝓝 (ν.toMeasure K)) := by
      have hdom := tendsto_lintegral_of_dominated_convergence (μ := ν.toMeasure)
        (F := fun m ξ => (Φ m ξ : ENNReal))
        (f := fun ξ => K.indicator (fun _ => (1 : ENNReal)) ξ)
        (fun _ => (1 : ENNReal))
        (fun m => (ENNReal.continuous_coe.comp (Φ m).continuous).measurable)
        (fun m => Eventually.of_forall fun ξ => ENNReal.coe_le_one_iff.mpr (hle1 m ξ))
        (by rw [lintegral_const, one_mul]; exact measure_ne_top ν.toMeasure univ)
        (Eventually.of_forall fun ξ => by
          by_cases hξ : ξ ∈ K <;>
            simpa [hξ, Function.comp_def] using
              ENNReal.continuous_coe.continuousAt.tendsto.comp (htend ξ))
      have hind : ∫⁻ ξ, K.indicator (fun _ => (1 : ENNReal)) ξ ∂ν.toMeasure = ν.toMeasure K := by
        rw [lintegral_indicator hK.measurableSet]; simp
      rwa [hind] at hdom
    have hbound_m : ∀ m, 1 - ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤
        ∫⁻ ξ, (Φ m ξ : ENNReal) ∂ν.toMeasure := by
      intro m
      have hlim_j := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlim) (Φ m)
      refine ge_of_tendsto hlim_j (Eventually.of_forall fun j => ?_)
      have hj_compl : (μ j).toMeasure Kᶜ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        hK_le (μ j).toMeasure ⟨j, rfl⟩
      have hj_K : 1 - ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ (μ j).toMeasure K := by
        have hadd : (μ j).toMeasure K + (μ j).toMeasure Kᶜ = 1 := by
          rw [measure_add_measure_compl hK.measurableSet, measure_univ]
        exact tsub_le_iff_right.mpr (hadd ▸ add_le_add le_rfl hj_compl)
      refine hj_K.trans ?_
      calc (μ j).toMeasure K
          = ∫⁻ ξ, K.indicator (fun _ => (1 : ENNReal)) ξ ∂(μ j).toMeasure := by
            rw [lintegral_indicator hK.measurableSet]; simp
        _ ≤ ∫⁻ ξ, (Φ m ξ : ENNReal) ∂(μ j).toMeasure := by
            refine lintegral_mono fun ξ => ?_
            by_cases hξ : ξ ∈ K
            · simp [hξ, heq1 m ξ hξ]
            · simp [hξ]
    have hν_K : 1 - ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ν.toMeasure K :=
      ge_of_tendsto hlim_ν (Eventually.of_forall hbound_m)
    have hadd : ν.toMeasure K + ν.toMeasure Kᶜ = 1 := by
      rw [measure_add_measure_compl hK.measurableSet, measure_univ]
    have hle1_eps : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ (by linarith) (by positivity))
    have hνK_ne : ν.toMeasure K ≠ ⊤ := measure_ne_top _ _
    have hcompl_eq : ν.toMeasure Kᶜ = 1 - ν.toMeasure K := by
      rw [← hadd, ENNReal.add_sub_cancel_left hνK_ne]
    rw [hcompl_eq]
    exact tsub_le_iff_left.mpr (by rwa [tsub_le_iff_right] at hν_K)
  choose K hK_comp hK_compl using hex_K
  -- Step 3: On each K n, restricted measures agree on all closed sets -> equal on all Borel sets!
  have hrestrict_eq : ∀ n : ℕ,
      (pushforwardMotion T ν).toMeasure.restrict (K n) = ν.toMeasure.restrict (K n) := by
    intro n
    haveI : IsFiniteMeasure ((pushforwardMotion T ν).toMeasure.restrict (K n)) := inferInstance
    haveI : IsFiniteMeasure (ν.toMeasure.restrict (K n)) := inferInstance
    refine MeasureTheory.ext_of_generate_finite {F : Set TemperedField | IsClosed F}
      borel_eq_generateFrom_isClosed isPiSystem_isClosed ?_ ?_
    · intro F hF
      rw [Measure.restrict_apply hF.measurableSet, Measure.restrict_apply hF.measurableSet]
      exact hcompact_eq (F ∩ K n) ((hK_comp n).inter_left hF)
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      exact hcompact_eq (K n) (hK_comp n)
  -- Step 4: Agree on every measurable set A by letting n → ∞
  apply Subtype.ext
  ext A hA
  have hfin_T : IsFiniteMeasure (pushforwardMotion T ν).toMeasure := inferInstance
  have hfin_ν : IsFiniteMeasure ν.toMeasure := inferInstance
  have hdiff : ∀ n : ℕ,
      |(pushforwardMotion T ν).toMeasure.real A - ν.toMeasure.real A| ≤ 2 / ((n : ℝ) + 1) := by
    intro n
    have hsub_eq : (pushforwardMotion T ν).toMeasure (A ∩ K n) = ν.toMeasure (A ∩ K n) := by
      have := congr_arg (fun m : Measure TemperedField => m A) (hrestrict_eq n)
      simpa only [Measure.restrict_apply hA] using this
    have hsplit : ∀ (ρ : FieldLaw),
        ρ.toMeasure.real A - ρ.toMeasure.real (A ∩ K n) ≤ ρ.toMeasure.real (K n)ᶜ := by
      intro ρ
      have hdisj : Disjoint (A ∩ K n) (A \ K n) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
      have h1 : ρ.toMeasure A = ρ.toMeasure (A ∩ K n) + ρ.toMeasure (A \ K n) := by
        rw [← measure_union hdisj (hA.diff (hK_comp n).measurableSet), Set.inter_union_diff]
      have h2 : ρ.toMeasure (A \ K n) ≤ ρ.toMeasure (K n)ᶜ :=
        measure_mono fun _ h => h.2
      have hreal : ρ.toMeasure.real A = ρ.toMeasure.real (A ∩ K n) + ρ.toMeasure.real (A \ K n) := by
        simp only [measureReal_def, h1, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have hreal2 : ρ.toMeasure.real (A \ K n) ≤ ρ.toMeasure.real (K n)ᶜ :=
        ENNReal.toReal_mono (measure_ne_top _ _) h2
      linarith
    have hmon : ∀ (ρ : FieldLaw), ρ.toMeasure.real (A ∩ K n) ≤ ρ.toMeasure.real A := fun ρ =>
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
    have hcompl_T : (pushforwardMotion T ν).toMeasure (K n)ᶜ = ν.toMeasure (K n)ᶜ := by
      have h1 := measure_add_measure_compl (μ := (pushforwardMotion T ν).toMeasure) (hK_comp n).measurableSet
      have h2 := measure_add_measure_compl (μ := ν.toMeasure) (hK_comp n).measurableSet
      rw [measure_univ] at h1 h2
      rw [hcompact_eq (K n) (hK_comp n)] at h1
      have hne : ν.toMeasure (K n) ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.add_sub_cancel_left hne (b := (pushforwardMotion T ν).toMeasure (K n)ᶜ), h1,
        ← h2, ENNReal.add_sub_cancel_left hne]
    have hcompl_real : ν.toMeasure.real (K n)ᶜ ≤ 1 / ((n : ℝ) + 1) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK_compl n)
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hcompl_T_real : (pushforwardMotion T ν).toMeasure.real (K n)ᶜ ≤ 1 / ((n : ℝ) + 1) := by
      rw [measureReal_def, hcompl_T]; exact hcompl_real
    have hA_int_real : (pushforwardMotion T ν).toMeasure.real (A ∩ K n) = ν.toMeasure.real (A ∩ K n) := by
      simp only [measureReal_def, hsub_eq]
    rw [abs_le]
    have s1 := hsplit (pushforwardMotion T ν)
    have s2 := hsplit ν
    have m1 := hmon (pushforwardMotion T ν)
    have m2 := hmon ν
    have hpos_inv : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    have htwo : 2 / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
    rw [hA_int_real] at s1 m1
    rw [htwo]
    constructor <;> linarith
  have hreal_eq : (pushforwardMotion T ν).toMeasure.real A = ν.toMeasure.real A := by
    apply eq_of_abs_sub_le_all
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
    have hlt : 2 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hε).mp hn
      nlinarith
    exact (hdiff n).trans hlt.le
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (pushforwardMotion T ν).toMeasure A)
    (measure_ne_top ν.toMeasure A)).mp hreal_eq

/-- Two Borel probability measures on `TemperedField` that agree on all bounded continuous
real-valued functions are equal as soon as one of them is tight. -/
private lemma fieldLaw_eq_of_tight_of_forall_bcf_eq
    {μ₁ μ₂ : FieldLaw}
    (htight : IsTightMeasureSet {(μ₂.toMeasure : Measure TemperedField)})
    (hbcf : ∀ Φ : BoundedContinuousFunction TemperedField ℝ,
      ∫ ξ, Φ ξ ∂μ₁.toMeasure = ∫ ξ, Φ ξ ∂μ₂.toMeasure) :
    μ₁ = μ₂ := by
  have hlint_eq_bcf : ∀ Φ : TemperedField →ᵇ ℝ≥0,
      ∫⁻ ξ, (Φ ξ : ENNReal) ∂μ₁.toMeasure = ∫⁻ ξ, (Φ ξ : ENNReal) ∂μ₂.toMeasure := by
    intro Φ
    obtain ⟨C, hC⟩ := Φ.map_bounded'
    have hbdd : ∀ ξ : TemperedField, ‖(Φ ξ : ℝ)‖ ≤ (Φ 0 : ℝ) + C := fun ξ => by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      have h1 : dist (Φ ξ) (Φ 0) ≤ C := hC ξ 0
      rw [NNReal.dist_eq, abs_le] at h1
      linarith
    let ΦR : BoundedContinuousFunction TemperedField ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun ξ => (Φ ξ : ℝ), NNReal.continuous_coe.comp Φ.continuous⟩ (2 * ((Φ 0 : ℝ) + C))
        (fun ξ η => by
          have h1 := hbdd ξ; have h2 := hbdd η
          rw [Real.dist_eq]
          calc |(Φ ξ : ℝ) - (Φ η : ℝ)| ≤ |(Φ ξ : ℝ)| + |(Φ η : ℝ)| := abs_sub _ _
            _ ≤ ((Φ 0 : ℝ) + C) + ((Φ 0 : ℝ) + C) := by
                rw [Real.norm_eq_abs] at h1 h2; linarith
            _ = 2 * ((Φ 0 : ℝ) + C) := by ring)
    have hEq_of : ∀ ρ : FieldLaw,
        ∫⁻ ξ, (Φ ξ : ENNReal) ∂ρ.toMeasure = ENNReal.ofReal (∫ ξ, ΦR ξ ∂ρ.toMeasure) := by
      intro ρ
      have hint : Integrable ΦR ρ.toMeasure :=
        Integrable.of_bound ΦR.continuous.aestronglyMeasurable ((Φ 0 : ℝ) + C)
          (Eventually.of_forall hbdd)
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun ξ => NNReal.coe_nonneg _)]
      refine lintegral_congr fun ξ => ?_
      change (Φ ξ : ENNReal) = ENNReal.ofReal (Φ ξ : ℝ)
      exact (ENNReal.ofReal_coe_nnreal).symm
    rw [hEq_of μ₁, hEq_of μ₂, hbcf ΦR]
  have hcompact_eq : ∀ K : Set TemperedField, IsCompact K →
      μ₁.toMeasure K = μ₂.toMeasure K := by
    intro K hK
    obtain ⟨Φ, hle1, _, htend⟩ := exists_outer_approx_compact K hK
    have hlim_of : ∀ (ρ : FieldLaw),
        Tendsto (fun m => ∫⁻ ξ, (Φ m ξ : ENNReal) ∂ρ.toMeasure) atTop (𝓝 (ρ.toMeasure K)) := by
      intro ρ
      have hdom := tendsto_lintegral_of_dominated_convergence (μ := ρ.toMeasure)
        (F := fun m ξ => (Φ m ξ : ENNReal))
        (f := fun ξ => K.indicator (fun _ => (1 : ENNReal)) ξ)
        (fun _ => (1 : ENNReal))
        (fun m => (ENNReal.continuous_coe.comp (Φ m).continuous).measurable)
        (fun m => Eventually.of_forall fun ξ => ENNReal.coe_le_one_iff.mpr (hle1 m ξ))
        (by rw [lintegral_const, one_mul]; exact measure_ne_top ρ.toMeasure univ)
        (Eventually.of_forall fun ξ => by
          by_cases hξ : ξ ∈ K <;>
            simpa [hξ, Function.comp_def] using
              ENNReal.continuous_coe.continuousAt.tendsto.comp (htend ξ))
      have hind : ∫⁻ ξ, K.indicator (fun _ => (1 : ENNReal)) ξ ∂ρ.toMeasure = ρ.toMeasure K := by
        rw [lintegral_indicator hK.measurableSet]; simp
      rwa [hind] at hdom
    have h1 := hlim_of μ₁
    have h2 := hlim_of μ₂
    simp_rw [hlint_eq_bcf] at h1
    exact tendsto_nhds_unique h1 h2
  have hex_K : ∀ n : ℕ, ∃ K : Set TemperedField, IsCompact K ∧
      μ₂.toMeasure Kᶜ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
    obtain ⟨K, hK, hK_le⟩ := htight (ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      (ENNReal.ofReal_pos.mpr (by positivity))
    exact ⟨K, hK, hK_le μ₂.toMeasure rfl⟩
  choose K hK_comp hK_compl using hex_K
  have hrestrict_eq : ∀ n : ℕ, μ₁.toMeasure.restrict (K n) = μ₂.toMeasure.restrict (K n) := by
    intro n
    haveI : IsFiniteMeasure (μ₁.toMeasure.restrict (K n)) := inferInstance
    haveI : IsFiniteMeasure (μ₂.toMeasure.restrict (K n)) := inferInstance
    refine MeasureTheory.ext_of_generate_finite {F : Set TemperedField | IsClosed F}
      borel_eq_generateFrom_isClosed isPiSystem_isClosed ?_ ?_
    · intro F hF
      rw [Measure.restrict_apply hF.measurableSet, Measure.restrict_apply hF.measurableSet]
      exact hcompact_eq (F ∩ K n) ((hK_comp n).inter_left hF)
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      exact hcompact_eq (K n) (hK_comp n)
  apply Subtype.ext
  ext A hA
  have hdiff : ∀ n : ℕ, |μ₁.toMeasure.real A - μ₂.toMeasure.real A| ≤ 2 / ((n : ℝ) + 1) := by
    intro n
    have hsub_eq : μ₁.toMeasure (A ∩ K n) = μ₂.toMeasure (A ∩ K n) := by
      have := congr_arg (fun m : Measure TemperedField => m A) (hrestrict_eq n)
      simpa only [Measure.restrict_apply hA] using this
    have hsplit : ∀ (ρ : FieldLaw),
        ρ.toMeasure.real A - ρ.toMeasure.real (A ∩ K n) ≤ ρ.toMeasure.real (K n)ᶜ := by
      intro ρ
      have hdisj : Disjoint (A ∩ K n) (A \ K n) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
      have h1 : ρ.toMeasure A = ρ.toMeasure (A ∩ K n) + ρ.toMeasure (A \ K n) := by
        rw [← measure_union hdisj (hA.diff (hK_comp n).measurableSet), Set.inter_union_sdiff]
      have h2 : ρ.toMeasure (A \ K n) ≤ ρ.toMeasure (K n)ᶜ := measure_mono fun _ h => h.2
      have hreal : ρ.toMeasure.real A = ρ.toMeasure.real (A ∩ K n) + ρ.toMeasure.real (A \ K n) := by
        simp only [measureReal_def, h1, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have hreal2 : ρ.toMeasure.real (A \ K n) ≤ ρ.toMeasure.real (K n)ᶜ :=
        ENNReal.toReal_mono (measure_ne_top _ _) h2
      linarith
    have hmon : ∀ (ρ : FieldLaw), ρ.toMeasure.real (A ∩ K n) ≤ ρ.toMeasure.real A := fun ρ =>
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
    have hcompl_eq : μ₁.toMeasure (K n)ᶜ = μ₂.toMeasure (K n)ᶜ := by
      have h1 := measure_add_measure_compl (μ := μ₁.toMeasure) (hK_comp n).measurableSet
      have h2 := measure_add_measure_compl (μ := μ₂.toMeasure) (hK_comp n).measurableSet
      rw [measure_univ] at h1 h2
      rw [hcompact_eq (K n) (hK_comp n)] at h1
      have hne : μ₂.toMeasure (K n) ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.add_sub_cancel_left hne (b := μ₁.toMeasure (K n)ᶜ), h1,
        ← h2, ENNReal.add_sub_cancel_left hne]
    have hcompl_real : μ₂.toMeasure.real (K n)ᶜ ≤ 1 / ((n : ℝ) + 1) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK_compl n)
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hcompl1_real : μ₁.toMeasure.real (K n)ᶜ ≤ 1 / ((n : ℝ) + 1) := by
      rw [measureReal_def, hcompl_eq]; exact hcompl_real
    have hA_int_real : μ₁.toMeasure.real (A ∩ K n) = μ₂.toMeasure.real (A ∩ K n) := by
      simp only [measureReal_def, hsub_eq]
    rw [abs_le]
    have s1 := hsplit μ₁; have s2 := hsplit μ₂
    have m1 := hmon μ₁; have m2 := hmon μ₂
    rw [hA_int_real] at s1 m1
    have htwo : 2 / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
    rw [htwo]; constructor <;> linarith
  have hreal_eq : μ₁.toMeasure.real A = μ₂.toMeasure.real A := by
    apply eq_of_abs_sub_le_all
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
    have hlt : 2 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hε).mp hn
      nlinarith
    exact (hdiff n).trans hlt.le
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁.toMeasure A)
    (measure_ne_top μ₂.toMeasure A)).mp hreal_eq

/-! ### 3. Pushforward conditional expectation and entire power series for Lemma 2 -/

/-- `L²`-adjoint pushforward of conditional expectation along `π : α → β` with `ν = μ.map π`. -/
private lemma exists_condExp_push
    {α β : Type*} [MeasurableSpace α] {mβ : MeasurableSpace β}
    {μ : Measure α} [IsProbabilityMeasure μ]
    {π : α → β} (hπ : @Measurable α β _ mβ π)
    {g : α → ℝ} (hg : MemLp g 2 μ) :
    letI : MeasurableSpace β := mβ
    let ν : Measure β := μ.map π
    ∃ h : β → ℝ,
      StronglyMeasurable h ∧
      Integrable h ν ∧
      (∀ E : Set β, MeasurableSet E →
        ∫ s in E, h s ∂ν = ∫ x in π ⁻¹' E, g x ∂μ) ∧
      ∫ s, |h s| ∂ν ≤ ∫ x, |g x| ∂μ := by
  letI : MeasurableSpace β := mβ
  let ν : Measure β := μ.map π
  haveI : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hπ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hmp : MeasurePreserving π μ ν := ⟨hπ, rfl⟩
  let pull : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
    (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) π hmp).toContinuousLinearMap
  let hLp : Lp ℝ 2 ν := ContinuousLinearMap.adjoint pull (hg.toLp g)
  let h : β → ℝ := (Lp.aestronglyMeasurable hLp).mk hLp
  have hsm : StronglyMeasurable h := (Lp.aestronglyMeasurable hLp).stronglyMeasurable_mk
  have hae : (hLp : β → ℝ) =ᵐ[ν] h := (Lp.aestronglyMeasurable hLp).ae_eq_mk
  have hint : Integrable h ν :=
    ((Lp.memLp hLp).integrable one_le_two).congr hae
  have hset : ∀ E : Set β, MeasurableSet E →
      ∫ s in E, h s ∂ν = ∫ x in π ⁻¹' E, g x ∂μ := by
    intro E hE
    let fE : Lp ℝ 2 ν := indicatorConstLp 2 hE (measure_ne_top ν E) (1 : ℝ)
    have hadj : inner ℝ fE hLp = inner ℝ (pull fE) (hg.toLp g) :=
      ContinuousLinearMap.adjoint_inner_right pull fE (hg.toLp g)
    have hlhs : inner ℝ fE hLp = ∫ s in E, h s ∂ν := by
      rw [L2.inner_def]
      have h1 : (fun s => inner ℝ (fE s) (hLp s)) =ᵐ[ν] E.indicator h := by
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := measure_ne_top ν E)
          (c := (1 : ℝ)), hae] with s hfE hh
        rw [hfE, hh, real_inner_eq_re_inner]
        by_cases hsE : s ∈ E <;> simp [hsE]
      rw [integral_congr_ae h1, integral_indicator hE]
    have hrhs : inner ℝ (pull fE) (hg.toLp g) = ∫ x in π ⁻¹' E, g x ∂μ := by
      rw [L2.inner_def]
      have hpull_ae : (pull fE : α → ℝ) =ᵐ[μ] (fun x => fE (π x)) :=
        Lp.coeFn_compMeasurePreserving fE hmp
      have hfE_comp : (fun x => fE (π x)) =ᵐ[μ] (π ⁻¹' E).indicator (fun _ => (1 : ℝ)) := by
        have hcomp := hmp.quasiMeasurePreserving.ae
          (indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := measure_ne_top ν E) (c := (1 : ℝ)))
        filter_upwards [hcomp] with x hx
        rw [hx]
        by_cases hxE : π x ∈ E
        · rw [Set.indicator_of_mem hxE, Set.indicator_of_mem (show x ∈ π ⁻¹' E from hxE)]
        · rw [Set.indicator_of_notMem hxE, Set.indicator_of_notMem (show x ∉ π ⁻¹' E from hxE)]
      have h1 : (fun x => inner ℝ ((pull fE) x) ((hg.toLp g) x)) =ᵐ[μ] (π ⁻¹' E).indicator g := by
        filter_upwards [hpull_ae, hfE_comp, hg.coeFn_toLp] with x hp hf hg_eq
        rw [hp, hf, hg_eq, RCLike.inner_apply, conj_trivial]
        by_cases hxE : x ∈ π ⁻¹' E
        · rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hxE, mul_one]
        · rw [Set.indicator_of_notMem hxE, Set.indicator_of_notMem hxE, mul_zero]
      rw [integral_congr_ae h1, integral_indicator (hπ hE)]
    exact hlhs.symm.trans (hadj.trans hrhs)
  refine ⟨h, hsm, hint, hset, ?_⟩
  let Ep : Set β := {s | 0 ≤ h s}
  let Em : Set β := {s | h s < 0}
  have hEp : MeasurableSet Ep := hsm.measurable measurableSet_Ici
  have hEm : MeasurableSet Em := hsm.measurable measurableSet_Iio
  have hdisj : Disjoint Ep Em :=
    Set.disjoint_left.mpr fun s (hp : 0 ≤ h s) (hm : h s < 0) => not_lt.mpr hp hm
  have hunion : Ep ∪ Em = univ := by ext s; simp [Ep, Em, le_or_gt]
  have habs_eq : ∫ s, |h s| ∂ν = (∫ s in Ep, h s ∂ν) - (∫ s in Em, h s ∂ν) := by
    rw [← setIntegral_univ, ← hunion, setIntegral_union hdisj hEm hint.abs.integrableOn
      hint.abs.integrableOn]
    have hp : ∫ s in Ep, |h s| ∂ν = ∫ s in Ep, h s ∂ν :=
      setIntegral_congr_fun hEp fun s hs => abs_of_nonneg hs
    have hm : ∫ s in Em, |h s| ∂ν = -(∫ s in Em, h s ∂ν) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun hEm fun s hs => abs_of_neg hs
    rw [hp, hm, sub_eq_add_neg]
  rw [habs_eq, hset Ep hEp, hset Em hEm]
  have hg_int : Integrable g μ := hg.integrable one_le_two
  have hp_le : ∫ x in π ⁻¹' Ep, g x ∂μ ≤ ∫ x in π ⁻¹' Ep, |g x| ∂μ :=
    setIntegral_mono_on hg_int.integrableOn hg_int.abs.integrableOn (hπ hEp) fun x _ =>
      le_abs_self (g x)
  have hm_le : -(∫ x in π ⁻¹' Em, g x ∂μ) ≤ ∫ x in π ⁻¹' Em, |g x| ∂μ := by
    rw [← integral_neg]
    exact setIntegral_mono_on hg_int.neg.integrableOn hg_int.abs.integrableOn (hπ hEm)
      fun x _ => neg_le_abs (g x)
  have hpre_disj : Disjoint (π ⁻¹' Ep) (π ⁻¹' Em) := hdisj.preimage π
  have hpre_union : π ⁻¹' Ep ∪ π ⁻¹' Em = univ := by
    rw [← preimage_union, hunion, preimage_univ]
  calc (∫ x in π ⁻¹' Ep, g x ∂μ) - (∫ x in π ⁻¹' Em, g x ∂μ)
      = (∫ x in π ⁻¹' Ep, g x ∂μ) + -(∫ x in π ⁻¹' Em, g x ∂μ) := sub_eq_add_neg _ _
    _ ≤ (∫ x in π ⁻¹' Ep, |g x| ∂μ) + (∫ x in π ⁻¹' Em, |g x| ∂μ) := add_le_add hp_le hm_le
    _ = ∫ x in π ⁻¹' Ep ∪ π ⁻¹' Em, |g x| ∂μ :=
        (setIntegral_union hpre_disj (hπ hEm) hg_int.abs.integrableOn hg_int.abs.integrableOn).symm
    _ = ∫ x, |g x| ∂μ := by rw [hpre_union, setIntegral_univ]

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Pull-out of a bounded `mβ`-measurable factor under set-integral equivalence. -/
private lemma setIntegral_mul_eq_of_forall_setIntegral_eq
    {α β : Type*} [MeasurableSpace α] {mβ : MeasurableSpace β}
    {μ : Measure α} [IsProbabilityMeasure μ]
    {π : α → β} (hπ : @Measurable α β _ mβ π)
    {dβ : β → ℝ} {dα : α → ℝ}
    (hdβ : Integrable dβ (letI := mβ; μ.map π))
    (hdα : Integrable dα μ)
    (heq : ∀ E : Set β, @MeasurableSet β mβ E →
      (letI := mβ; ∫ s in E, dβ s ∂(μ.map π)) = ∫ x in π ⁻¹' E, dα x ∂μ)
    {g : β → ℝ} (hg_meas : @Measurable β ℝ mβ _ g) {M : ℝ} (hM : ∀ s, |g s| ≤ M)
    {E : Set β} (hE : @MeasurableSet β mβ E) :
    (letI := mβ; ∫ s in E, g s * dβ s ∂(μ.map π)) =
      ∫ x in π ⁻¹' E, g (π x) * dα x ∂μ := by
  letI : MeasurableSpace β := mβ
  let ν : Measure β := μ.map π
  by_cases hα : Nonempty α
  · obtain ⟨a0⟩ := hα
    have hMnn : 0 ≤ M := le_trans (abs_nonneg _) (hM (π a0))
    have happrox : ∀ n : ℕ, ∃ (gs : β → ℝ),
        (∀ s, |g s - gs s| ≤ (2 * M + 1) / ((n : ℝ) + 1)) ∧
        (∀ s, |gs s| ≤ M + 1) ∧
        Integrable (fun s => gs s * dβ s) ν ∧
        Integrable (fun x => gs (π x) * dα x) μ ∧
        ∫ s in E, gs s * dβ s ∂ν = ∫ x in π ⁻¹' E, gs (π x) * dα x ∂μ := by
      intro n
      let N : ℕ := n + 1
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      let step : ℝ := (2 * M + 1) / (N : ℝ)
      have hstep_pos : 0 < step := by positivity
      let leftPt (j : Fin N) : ℝ := -M + (j : ℝ) * step
      let rightPt (j : Fin N) : ℝ := -M + ((j : ℝ) + 1) * step
      let Aj (j : Fin N) : Set β := g ⁻¹' Ico (leftPt j) (rightPt j)
      have hAj_meas : ∀ j : Fin N, MeasurableSet (Aj j) :=
        fun j => hg_meas measurableSet_Ico
      let gs : β → ℝ := fun s => ∑ j : Fin N, (Aj j).indicator (fun _ => leftPt j) s
      have hgs_meas : Measurable gs :=
        Finset.measurable_sum _ fun j _ => measurable_const.indicator (hAj_meas j)
      have hcover : ∀ s : β, ∃! j : Fin N, s ∈ Aj j := by
        intro s
        have hlo : 0 ≤ g s + M := by linarith [(abs_le.mp (hM s)).1]
        have hhi : g s + M < (N : ℝ) * step := by
          have : (N : ℝ) * step = 2 * M + 1 := by
            dsimp [step]; field_simp
          linarith [(abs_le.mp (hM s)).2]
        let k : ℕ := Nat.floor ((g s + M) / step)
        have hk_lt : k < N := by
          have h1 : (g s + M) / step < (N : ℝ) := (div_lt_iff₀ hstep_pos).mpr (by linarith)
          have h2 : (k : ℝ) ≤ (g s + M) / step := Nat.floor_le (div_nonneg hlo hstep_pos.le)
          exact_mod_cast lt_of_le_of_lt h2 h1
        refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
        · show leftPt ⟨k, hk_lt⟩ ≤ g s ∧ g s < rightPt ⟨k, hk_lt⟩
          have hfl := Nat.floor_le (div_nonneg hlo hstep_pos.le)
          have hlt := Nat.lt_floor_add_one ((g s + M) / step)
          have h1 := (le_div_iff₀ hstep_pos).mp hfl
          have h2 := (div_lt_iff₀ hstep_pos).mp hlt
          dsimp [leftPt, rightPt]; constructor <;> linarith
        · intro j hj
          ext
          have h1 : (j : ℝ) * step ≤ g s + M := by dsimp [Aj, leftPt] at hj; linarith [hj.1]
          have h2 : g s + M < ((j : ℝ) + 1) * step := by dsimp [Aj, rightPt] at hj; linarith [hj.2]
          have h1' : (j : ℝ) ≤ (g s + M) / step := (le_div_iff₀ hstep_pos).mpr h1
          have h2' : (g s + M) / step < (j : ℝ) + 1 := (div_lt_iff₀ hstep_pos).mpr h2
          have hfloor : k = j.val :=
            (Nat.floor_eq_iff (div_nonneg hlo hstep_pos.le)).mpr ⟨h1', h2'⟩
          exact hfloor.symm
      have hgs_close : ∀ s, |g s - gs s| ≤ step := by
        intro s
        obtain ⟨j, hj, huniq⟩ := hcover s
        have hgs_eq : gs s = leftPt j := by
          dsimp [gs]
          rw [Finset.sum_eq_single j]
          · simp [hj]
          · intro i _ hij; simp [show s ∉ Aj i from fun hi => hij (huniq i hi)]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hgs_eq, abs_le]
        dsimp [Aj, leftPt, rightPt] at hj ⊢
        constructor <;> linarith [hj.1, hj.2]
      have hgs_bdd : ∀ s, |gs s| ≤ M + 1 := by
        intro s
        obtain ⟨j, hj, huniq⟩ := hcover s
        have hgs_eq : gs s = leftPt j := by
          dsimp [gs]
          rw [Finset.sum_eq_single j]
          · simp [hj]
          · intro i _ hij; simp [show s ∉ Aj i from fun hi => hij (huniq i hi)]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hgs_eq, abs_le]
        dsimp [Aj, leftPt, rightPt] at hj ⊢
        have h1 : -M ≤ leftPt j := by dsimp [leftPt]; nlinarith [Nat.cast_nonneg (α := ℝ) j.val]
        have h2 : leftPt j ≤ g s := hj.1
        have h3 : g s ≤ M := (abs_le.mp (hM s)).2
        constructor <;> linarith
      have hint_β : Integrable (fun s => gs s * dβ s) ν :=
        hdβ.bdd_mul hgs_meas.aestronglyMeasurable (Eventually.of_forall fun s => by
          simpa [Real.norm_eq_abs] using hgs_bdd s)
      have hint_α : Integrable (fun x => gs (π x) * dα x) μ :=
        hdα.bdd_mul (hgs_meas.comp hπ).aestronglyMeasurable (Eventually.of_forall fun x => by
          simpa [Real.norm_eq_abs] using hgs_bdd (π x))
      have hgs_eq_int : ∫ s in E, gs s * dβ s ∂ν = ∫ x in π ⁻¹' E, gs (π x) * dα x ∂μ := by
        have hterm_β : ∀ j : Fin N, IntegrableOn (fun s => (Aj j).indicator (fun _ => leftPt j) s * dβ s) E ν := by
          intro j
          refine (hdβ.abs.const_mul (|leftPt j|)).integrableOn.mono' ?_ (Eventually.of_forall fun s => ?_)
          · exact ((measurable_const.indicator (hAj_meas j)).aestronglyMeasurable.mul
              hdβ.aestronglyMeasurable).restrict
          · rw [Real.norm_eq_abs]
            by_cases hs : s ∈ Aj j
            · simp [hs, abs_mul]
            · simp [hs]; positivity
        have hterm_α : ∀ j : Fin N, IntegrableOn (fun x => (Aj j).indicator (fun _ => leftPt j) (π x) * dα x) (π ⁻¹' E) μ := by
          intro j
          refine (hdα.abs.const_mul (|leftPt j|)).integrableOn.mono' ?_ (Eventually.of_forall fun x => ?_)
          · exact (((measurable_const.indicator (hAj_meas j)).comp hπ).aestronglyMeasurable.mul
              hdα.aestronglyMeasurable).restrict
          · rw [Real.norm_eq_abs]
            by_cases hx : π x ∈ Aj j
            · simp [hx, abs_mul]
            · simp [hx]; positivity
        have h1 : ∫ s in E, gs s * dβ s ∂ν =
            ∑ j : Fin N, ∫ s in E, (Aj j).indicator (fun _ => leftPt j) s * dβ s ∂ν := by
          simp_rw [gs, Finset.sum_mul]
          exact integral_finset_sum_aux Finset.univ _ fun j _ => hterm_β j
        have h2 : ∫ x in π ⁻¹' E, gs (π x) * dα x ∂μ =
            ∑ j : Fin N, ∫ x in π ⁻¹' E, (Aj j).indicator (fun _ => leftPt j) (π x) * dα x ∂μ := by
          simp_rw [gs, Finset.sum_mul]
          exact integral_finset_sum_aux Finset.univ _ fun j _ => hterm_α j
        rw [h1, h2]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hβ_ind : (fun s => (Aj j).indicator (fun _ => leftPt j) s * dβ s) =
            (Aj j).indicator (fun s => leftPt j * dβ s) := by
          funext s; by_cases hs : s ∈ Aj j <;> simp [hs]
        have hα_ind : (fun x => (Aj j).indicator (fun _ => leftPt j) (π x) * dα x) =
            (π ⁻¹' Aj j).indicator (fun x => leftPt j * dα x) := by
          funext x; by_cases hx : π x ∈ Aj j <;> simp [hx]
        rw [hβ_ind, hα_ind, setIntegral_indicator (hAj_meas j), setIntegral_indicator (hπ (hAj_meas j)),
          integral_const_mul, integral_const_mul, ← preimage_inter]
        congr 1
        exact heq (E ∩ Aj j) (hE.inter (hAj_meas j))
      exact ⟨gs, by simpa [step, N] using hgs_close, hgs_bdd, hint_β, hint_α, hgs_eq_int⟩
    have hint_gβ : Integrable (fun s => g s * dβ s) ν :=
      hdβ.bdd_mul hg_meas.aestronglyMeasurable (Eventually.of_forall fun s => by
        simpa [Real.norm_eq_abs] using hM s)
    have hint_gα : Integrable (fun x => g (π x) * dα x) μ :=
      hdα.bdd_mul (hg_meas.comp hπ).aestronglyMeasurable (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using hM (π x))
    apply eq_of_abs_sub_le_all
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * M + 1) * ((∫ s, |dβ s| ∂ν) + (∫ x, |dα x| ∂μ) + 1) / ε)
    obtain ⟨gs, hclose, _, hint_gsβ, hint_gsα, hgs_eq⟩ := happrox n
    have h1 : |∫ s in E, g s * dβ s ∂ν - ∫ s in E, gs s * dβ s ∂ν| ≤
        (2 * M + 1) / ((n : ℝ) + 1) * ∫ s, |dβ s| ∂ν := by
      rw [← integral_sub hint_gβ.integrableOn hint_gsβ.integrableOn]
      calc |∫ s in E, (g s * dβ s - gs s * dβ s) ∂ν|
          ≤ ∫ s in E, |g s * dβ s - gs s * dβ s| ∂ν :=
            norm_integral_le_integral_norm (fun s => g s * dβ s - gs s * dβ s)
        _ ≤ ∫ s in E, ((2 * M + 1) / ((n : ℝ) + 1)) * |dβ s| ∂ν := by
            refine setIntegral_mono_on (hint_gβ.sub hint_gsβ).abs.integrableOn
              (hdβ.abs.const_mul _).integrableOn hE fun s _ => ?_
            rw [← sub_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right (hclose s) (abs_nonneg _)
        _ = ((2 * M + 1) / ((n : ℝ) + 1)) * ∫ s in E, |dβ s| ∂ν := integral_const_mul _ _
        _ ≤ ((2 * M + 1) / ((n : ℝ) + 1)) * ∫ s, |dβ s| ∂ν := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact setIntegral_le_integral hdβ.abs (Eventually.of_forall fun _ => abs_nonneg _)
    have h2 : |∫ x in π ⁻¹' E, g (π x) * dα x ∂μ - ∫ x in π ⁻¹' E, gs (π x) * dα x ∂μ| ≤
        (2 * M + 1) / ((n : ℝ) + 1) * ∫ x, |dα x| ∂μ := by
      rw [← integral_sub hint_gα.integrableOn hint_gsα.integrableOn]
      calc |∫ x in π ⁻¹' E, (g (π x) * dα x - gs (π x) * dα x) ∂μ|
          ≤ ∫ x in π ⁻¹' E, |g (π x) * dα x - gs (π x) * dα x| ∂μ :=
            norm_integral_le_integral_norm (fun x => g (π x) * dα x - gs (π x) * dα x)
        _ ≤ ∫ x in π ⁻¹' E, ((2 * M + 1) / ((n : ℝ) + 1)) * |dα x| ∂μ := by
            refine setIntegral_mono_on (hint_gα.sub hint_gsα).abs.integrableOn
              (hdα.abs.const_mul _).integrableOn (hπ hE) fun x _ => ?_
            rw [← sub_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right (hclose (π x)) (abs_nonneg _)
        _ = ((2 * M + 1) / ((n : ℝ) + 1)) * ∫ x in π ⁻¹' E, |dα x| ∂μ := integral_const_mul _ _
        _ ≤ ((2 * M + 1) / ((n : ℝ) + 1)) * ∫ x, |dα x| ∂μ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact setIntegral_le_integral hdα.abs (Eventually.of_forall fun _ => abs_nonneg _)
    have htri : |∫ s in E, g s * dβ s ∂ν - ∫ x in π ⁻¹' E, g (π x) * dα x ∂μ| ≤
        |∫ s in E, g s * dβ s ∂ν - ∫ s in E, gs s * dβ s ∂ν| +
        |∫ x in π ⁻¹' E, g (π x) * dα x ∂μ - ∫ x in π ⁻¹' E, gs (π x) * dα x ∂μ| := by
      rw [hgs_eq]
      have hsplit : (∫ s in E, g s * dβ s ∂ν) - (∫ x in π ⁻¹' E, g (π x) * dα x ∂μ) =
          ((∫ s in E, g s * dβ s ∂ν) - (∫ x in π ⁻¹' E, gs (π x) * dα x ∂μ)) +
          ((∫ x in π ⁻¹' E, gs (π x) * dα x ∂μ) - (∫ x in π ⁻¹' E, g (π x) * dα x ∂μ)) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans_eq (by congr 1; exact abs_sub_comm _ _)
    have hden_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hbound_eps : (2 * M + 1) / ((n : ℝ) + 1) * ((∫ s, |dβ s| ∂ν) + (∫ x, |dα x| ∂μ)) ≤ ε := by
      have h1 : (2 * M + 1) * ((∫ s, |dβ s| ∂ν) + (∫ x, |dα x| ∂μ) + 1) < (n : ℝ) * ε :=
        (div_lt_iff₀ hε).mp hn
      have hM1 : 0 ≤ 2 * M + 1 := by linarith
      have h2 : (2 * M + 1) * ((∫ s, |dβ s| ∂ν) + (∫ x, |dα x| ∂μ)) ≤ ε * ((n : ℝ) + 1) := by
        have hstep1 : (2 * M + 1) * ((∫ s, |dβ s| ∂ν) + (∫ x, |dα x| ∂μ)) ≤
            (2 * M + 1) * ((∫ s, |dβ s| ∂ν) + (∫ x, |dα x| ∂μ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hM1
        have hstep2 : (n : ℝ) * ε ≤ ε * ((n : ℝ) + 1) := by
          rw [mul_add, mul_one, mul_comm (n : ℝ) ε]; linarith
        exact (hstep1.trans h1.le).trans hstep2
      rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      exact h2
    calc |∫ s in E, g s * dβ s ∂ν - ∫ x in π ⁻¹' E, g (π x) * dα x ∂μ|
        ≤ (2 * M + 1) / ((n : ℝ) + 1) * (∫ s, |dβ s| ∂ν) +
          (2 * M + 1) / ((n : ℝ) + 1) * (∫ x, |dα x| ∂μ) := htri.trans (add_le_add h1 h2)
      _ = (2 * M + 1) / ((n : ℝ) + 1) * ((∫ s, |dβ s| ∂ν) + (∫ x, |dα x| ∂μ)) := by ring
      _ ≤ ε := hbound_eps
  · haveI : IsEmpty α := not_nonempty_iff.mp hα
    have hμ0 : μ = 0 := by
      ext s _; have : s = ∅ := Set.eq_empty_of_isEmpty s; simp [this]
    have hprob := measure_univ (μ := μ)
    rw [hμ0] at hprob
    simp at hprob

/-- Any complex power series `∑' k, (((b - z) / 2)^k / k!) * a_k` with `R^k / k! * |a_k|`
summable for every `R : ℕ` defines an entire analytic function on `ℂ`. -/
private lemma analyticOnNhd_exp_series (b : ℝ) (a : ℕ → ℝ)
    (hsumm : ∀ R : ℕ, Summable (fun k : ℕ => ((R : ℝ) ^ k / (k.factorial : ℝ)) * |a k|)) :
    AnalyticOnNhd ℂ
      (fun z : ℂ => ∑' k : ℕ, (((b - z) / 2) ^ k / (k.factorial : ℂ)) * (a k : ℂ)) univ := by
  rw [Complex.analyticOnNhd_univ_iff_differentiable]
  intro z₀
  let R₀ : ℝ := ‖z₀‖ + 2
  have hR₀ : 0 < R₀ := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt ((|b| + R₀) / 2 + 1)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
    have h0 : 0 ≤ (|b| + R₀) / 2 := by positivity
    linarith
  let g : ℕ → ℂ → ℂ := fun k z => (((b - z) / 2) ^ k / (k.factorial : ℂ)) * (a k : ℂ)
  let g' : ℕ → ℂ → ℂ := fun k z =>
    match k with
    | 0 => 0
    | k + 1 => -(((b - z) / 2) ^ k / (2 * (k.factorial : ℂ))) * (a (k + 1) : ℂ)
  have hderiv : ∀ k z, z ∈ Metric.ball (0 : ℂ) R₀ → HasDerivAt (g k) (g' k z) z := by
    intro k z _
    cases k with
    | zero =>
      dsimp [g, g']
      simpa using hasDerivAt_const z ((1 : ℂ) * (a 0 : ℂ))
    | succ k =>
      dsimp [g, g']
      have hlin : HasDerivAt (fun w : ℂ => ((b : ℂ) - w) / 2) (-1 / 2 : ℂ) z := by
        have h1 : HasDerivAt (fun w : ℂ => (b : ℂ) - w) (-1 : ℂ) z :=
          (hasDerivAt_const z (b : ℂ)).sub (hasDerivAt_id z) |>.congr_deriv (by ring)
        exact h1.div_const 2
      have hpow : HasDerivAt (fun w : ℂ => (((b : ℂ) - w) / 2) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (((b : ℂ) - z) / 2) ^ k * (-1 / 2 : ℂ)) z :=
        hlin.pow (k + 1)
      have hdiv := (hpow.div_const (((k + 1).factorial : ℕ) : ℂ)).mul_const (a (k + 1) : ℂ)
      refine hdiv.congr_deriv ?_
      have hfac : (((k + 1).factorial : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac]
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
  let u : ℕ → ℝ := fun k => (((2 * M : ℕ) : ℝ) ^ k / (k.factorial : ℝ)) * |a k|
  have hu : Summable u := hsumm (2 * M)
  have hbound : ∀ k z, z ∈ Metric.ball (0 : ℂ) R₀ → ‖g' k z‖ ≤ u k := by
    intro k z hz
    cases k with
    | zero =>
      dsimp [g', u]; simp only [norm_zero]; positivity
    | succ k =>
      dsimp [g', u]
      have hz_lt : ‖z‖ < R₀ := by simpa [Metric.mem_ball] using hz
      have hbz : ‖((b : ℂ) - z) / 2‖ ≤ (M : ℝ) := by
        rw [norm_div, Complex.norm_ofNat]
        calc ‖(b : ℂ) - z‖ / 2
            ≤ (‖(b : ℂ)‖ + ‖z‖) / 2 := by gcongr; exact norm_sub_le _ _
          _ ≤ (|b| + R₀) / 2 := by
              rw [Complex.norm_real, Real.norm_eq_abs]; linarith
          _ ≤ (M : ℝ) := by linarith
      rw [norm_mul, norm_neg, norm_div, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs]
      have hpow_le : ‖((b : ℂ) - z) / 2‖ ^ k ≤ (M : ℝ) ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) hbz k
      have hcoeff_le : (M : ℝ) ^ k / (2 * (k.factorial : ℝ)) ≤
          ((2 * M : ℕ) : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℝ)) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hfac]
        have hk_le : (k + 1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
        have hpow_split : ((2 * M : ℕ) : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * (M : ℝ) ^ (k + 1) := by
          push_cast; rw [mul_pow]
        rw [hpow_split, pow_succ]
        have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (M : ℝ) ^ k * ((k + 1 : ℝ) * (k.factorial : ℝ)) ≤
            (M : ℝ) ^ k * ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ)) := by gcongr
        have h2 : (M : ℝ) ^ k * ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ)) ≤
            (2 : ℝ) ^ (k + 1) * ((M : ℝ) ^ k * (M : ℝ)) * (2 * (k.factorial : ℝ)) := by
          have : (1 : ℝ) ≤ 2 * (M : ℝ) := by linarith
          have hnn : 0 ≤ (2 : ℝ) ^ (k + 1) * (M : ℝ) ^ k * (k.factorial : ℝ) := by positivity
          nlinarith
        exact h1.trans h2
      calc ‖((b : ℂ) - z) / 2‖ ^ k / (2 * (k.factorial : ℝ)) * |a (k + 1)|
          ≤ (M : ℝ) ^ k / (2 * (k.factorial : ℝ)) * |a (k + 1)| := by gcongr
        _ ≤ ((2 * M : ℕ) : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) * |a (k + 1)| := by gcongr
  have hg0 : Summable (fun k => g k 0) := by
    refine Summable.of_norm_bounded (hsumm M) fun k => ?_
    dsimp [g]
    rw [sub_zero, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs]
    have hb2 : ‖(b : ℂ) / 2‖ ≤ (M : ℝ) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]; linarith
    gcongr
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) R₀ := by
    simp [Metric.mem_ball, R₀]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R₀ := by
    simp [Metric.mem_ball, hR₀]
  exact (hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R₀).isPreconnected hderiv hbound h0_mem hg0 hz₀_mem).differentiableAt

/-- Elementary bound `|x|^k / k! ≤ exp |x|` for real `x` and `k : ℕ`. -/
private lemma abs_pow_div_factorial_le_exp (x : ℝ) (k : ℕ) :
    |x| ^ k / (k.factorial : ℝ) ≤ Real.exp |x| :=
  Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k

/-- Helper: `Real.exp x = ∑' k : ℕ, x ^ k / k!`. -/
private lemma real_exp_eq_tsum_div (x : ℝ) :
    Real.exp x = ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Helper: `Summable f` for nonnegative `f : ℕ → ℝ` iff `∑' k, ENNReal.ofReal (f k) ≠ ⊤`. -/
private lemma summable_iff_tsum_ofReal_ne_top {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    Summable f ↔ ∑' k : ℕ, ENNReal.ofReal (f k) ≠ ⊤ := by
  have hcoe : (fun k => ENNReal.ofReal (f k)) = fun k => ((f k).toNNReal : ENNReal) := rfl
  rw [hcoe, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  have heq : (fun k => ((f k).toNNReal : ℝ)) = f := by
    funext k; exact Real.coe_toNNReal (f k) (hf k)
  rw [heq]

/-- Helper: `Integrable (fun s => ∑' k, f k s) μ` from `∑' k, ∫⁻ s, ‖f k s‖ₑ ∂μ ≠ ⊤`. -/
private lemma integrable_tsum_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (hsum : ∑' k : ℕ, ∫⁻ s, ‖f k s‖ₑ ∂μ ≠ ⊤) :
    Integrable (fun s => ∑' k : ℕ, f k s) μ := by
  refine ⟨AEStronglyMeasurable.tsum hf, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hsum)
  rw [← lintegral_tsum fun k => (hf k).enorm]
  refine lintegral_mono fun s => ?_
  calc ‖∑' k : ℕ, f k s‖ₑ
      ≤ ∑' k : ℕ, ‖f k s‖ₑ := enorm_tsum_le_tsum_enorm

/-- From `J` exponential tilt, `T_{L, m}` and `T_{L, b}` are mutually absolutely continuous
for every real `m`. -/
private lemma torusLaw_ae_iff_of_tilt
    {μ_m μ_b : Measure TemperedField} {J : ProbabilityMeasure (TemperedField × ℝ)}
    {b m : ℝ}
    (hJ_fst : J.toMeasure.map Prod.fst = μ_b)
    (hJ_exp : ∀ A : ℝ, 0 < A →
      Integrable (fun p : TemperedField × ℝ => Real.exp (A * |p.2|)) J.toMeasure)
    (hJ_tilt : ∀ (G : TemperedField → ℝ), Measurable G → (∃ M, ∀ ξ, |G ξ| ≤ M) →
      ∫ ξ, G ξ ∂μ_m =
        (∫ p : TemperedField × ℝ, G p.1 * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure) /
        (∫ p : TemperedField × ℝ, Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure))
    {E : Set TemperedField} (hE : MeasurableSet E) :
    μ_m E = 0 ↔ μ_b E = 0 := by
  have hint_exp : Integrable (fun p : TemperedField × ℝ => Real.exp ((b - m) * p.2 / 2)) J.toMeasure := by
    refine (hJ_exp (|b - m| / 2 + 1) (by positivity)).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have h1 : (b - m) * p.2 / 2 ≤ |(b - m) * p.2 / 2| := le_abs_self _
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      nlinarith [abs_nonneg p.2]
  have hZ_pos : 0 < ∫ p : TemperedField × ℝ, Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) hint_exp).mpr ?_
    have hsupp : Function.support (fun p : TemperedField × ℝ => Real.exp ((b - m) * p.2 / 2)) = univ := by
      ext p; simp [(Real.exp_pos _).ne']
    rw [hsupp, measure_univ]; exact one_pos
  have hG_meas : Measurable (E.indicator (fun _ : TemperedField => (1 : ℝ))) :=
    measurable_const.indicator hE
  have hG_bdd : ∃ M : ℝ, ∀ ξ, |E.indicator (fun _ : TemperedField => (1 : ℝ)) ξ| ≤ M :=
    ⟨1, fun ξ => by by_cases h : ξ ∈ E <;> simp [h]⟩
  have hEq := hJ_tilt _ hG_meas hG_bdd
  have hlhs : ∫ ξ, E.indicator (fun _ => (1 : ℝ)) ξ ∂μ_m = (μ_m E).toReal := by
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have hrhs_num : ∫ p : TemperedField × ℝ,
      E.indicator (fun _ => (1 : ℝ)) p.1 * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure =
      ∫ p in Prod.fst ⁻¹' E, Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure := by
    have hfun : (fun p : TemperedField × ℝ =>
        E.indicator (fun _ => (1 : ℝ)) p.1 * Real.exp ((b - m) * p.2 / 2)) =
        (Prod.fst ⁻¹' E).indicator (fun p => Real.exp ((b - m) * p.2 / 2)) := by
      funext p; by_cases hp : p.1 ∈ E <;> simp [hp]
    rw [hfun, integral_indicator (measurable_fst hE)]
  rw [hlhs, hrhs_num] at hEq
  have hμb_eq : μ_b E = J.toMeasure (Prod.fst ⁻¹' E) := by
    rw [← hJ_fst, Measure.map_apply measurable_fst hE]
  have hfin_m : μ_m E ≠ ⊤ := by
    have huniv := hJ_tilt (fun _ => 1) measurable_const ⟨1, fun _ => by norm_num⟩
    simp only [integral_const, smul_eq_mul, mul_one, one_mul, div_self hZ_pos.ne'] at huniv
    have huniv_ne : μ_m univ ≠ ⊤ := by
      intro htop
      rw [measureReal_def, htop, ENNReal.toReal_top] at huniv
      norm_num at huniv
    exact ne_top_of_le_ne_top huniv_ne (measure_mono (subset_univ E))
  have h1 : μ_m E = 0 ↔ (μ_m E).toReal = 0 := by
    rw [ENNReal.toReal_eq_zero_iff]; simp [hfin_m]
  have h2 : (μ_m E).toReal = 0 ↔
      ∫ p in Prod.fst ⁻¹' E, Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure = 0 := by
    rw [hEq, div_eq_zero_iff]
    simp [hZ_pos.ne']
  have h3 : (∫ p in Prod.fst ⁻¹' E, Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure = 0) ↔
      J.toMeasure (Prod.fst ⁻¹' E) = 0 := by
    rw [integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      hint_exp.integrableOn]
    constructor
    · intro hae
      have hzero : ∀ᵐ p ∂(J.toMeasure.restrict (Prod.fst ⁻¹' E)), False :=
        hae.mono fun p hp => (Real.exp_pos _).ne' hp
      rw [ae_iff] at hzero
      simpa [Measure.restrict_apply_univ] using hzero
    · intro hnull
      have : J.toMeasure.restrict (Prod.fst ⁻¹' E) = 0 := by
        rw [Measure.restrict_eq_zero]; exact hnull
      rw [this]; simp [Filter.EventuallyEq]
  rw [h1, h2, h3, hμb_eq]

/-- Derivation (the paper, §4) of the joint subsequential limit `J` of `(X_a, Q_a)` at base mass `b`
and its exponential-tilt marginal identification `T_{L,m}` for every real mass `m`, proved from
the explicit periodic lattice Gibbs measure, `Goel287Inputs.torus_mesh_weak_limit`,
`Goel287Inputs.prop_3_2_mass_shift`, and model-independent Prokhorov product compactness. -/
private lemma torus_joint_limit_and_tilt
    (S : Phi4Setup) (hG : Goel287Inputs S) (hStd : StandardAnalysisInputs)
    (b : ℝ) (hb : hG.b_high ≤ b) (k : ℕ) (hk : hG.k_min ≤ k) :
    ∃ J : ProbabilityMeasure (TemperedField × ℝ),
      J.toMeasure.map Prod.fst = (S.torusLaw k b).toMeasure ∧
      (∀ A : ℝ, 0 < A →
        Integrable (fun p : TemperedField × ℝ => Real.exp (A * |p.2|)) J.toMeasure) ∧
      (∀ (m : ℝ) (G : TemperedField → ℝ), Measurable G → (∃ M, ∀ ω, |G ω| ≤ M) →
        ∫ ω, G ω ∂(S.torusLaw k m).toMeasure =
          (∫ p : TemperedField × ℝ, G p.1 * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure) /
          (∫ p : TemperedField × ℝ, Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure)) := by
  let hL := dyadicHalf k
  let μb : ∀ n : ℕ, Measure (LatSite n hL → ℝ) := fun n =>
    latticeGibbsMeasure n hL S.lam (1 + b + S.B_a n)
  have hprob_b : ∀ n, IsProbabilityMeasure (μb n) := fun n =>
    latticeGibbsMeasure_isProbabilityMeasure n hL S.lam (1 + b + S.B_a n) S.hlam
  let pairMap : ∀ n : ℕ, (LatSite n hL → ℝ) → TemperedField × ℝ := fun n φ =>
    (latticeToField n hL φ, latticeCenteredSquare n hL (S.C_a0 n) φ)
  have hpair_cont : ∀ n : ℕ, Continuous (pairMap n) := by
    intro n
    refine Continuous.prodMk ?_ ?_
    · unfold latticeToField; fun_prop
    · unfold latticeCenteredSquare; fun_prop
  let ν : ℕ → ProbabilityMeasure (TemperedField × ℝ) := fun n =>
    haveI := hprob_b n
    ⟨(μb n).map (pairMap n),
      ⟨by rw [Measure.map_apply (hpair_cont n).measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  have hexp_lat : ∀ A : ℝ, 0 < A → ∃ C n₀, ∀ n, n₀ ≤ n →
      ∫ φ, Real.exp (A * |latticeCenteredSquare n hL (S.C_a0 n) φ|) ∂(μb n) ≤ C :=
    fun A hA => lattice_exp_moment_of_mass_shift S hG b hb k hk A hA
  have hν_fst : ∀ Φ : BoundedContinuousFunction TemperedField ℝ,
      Tendsto (fun n => ∫ p, Φ p.1 ∂(ν n).toMeasure) atTop
        (𝓝 (∫ ω, Φ ω ∂(S.torusLaw k b).toMeasure)) := by
    intro Φ
    have heq : ∀ n, ∫ p, Φ p.1 ∂(ν n).toMeasure = ∫ φ, Φ (latticeToField n hL φ) ∂(μb n) := by
      intro n
      haveI := hprob_b n
      exact integral_map (hpair_cont n).measurable.aemeasurable
        (Φ.continuous.comp continuous_fst).aestronglyMeasurable
    simp_rw [heq]
    exact (hG.torus_mesh_weak_limit k hk b).2 Φ
  have hν_abs : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Integrable (fun p : TemperedField × ℝ => |p.2|) (ν n).toMeasure ∧
      ∫ p, |p.2| ∂(ν n).toMeasure ≤ C := by
    obtain ⟨C, n₀, hC⟩ := hexp_lat 1 zero_lt_one
    refine ⟨C, n₀, fun n hn => ?_⟩
    haveI := hprob_b n
    have hint_exp := latticeGibbsMeasure_integrable_exp_abs_Q n hL S.lam (1 + b + S.B_a n) (S.C_a0 n) 1 S.hlam
    have hQ_cont : Continuous (latticeCenteredSquare n hL (S.C_a0 n)) := by
      unfold latticeCenteredSquare; fun_prop
    have hint_abs : Integrable (fun φ => |latticeCenteredSquare n hL (S.C_a0 n) φ|) (μb n) :=
      hint_exp.mono' hQ_cont.abs.aestronglyMeasurable (Eventually.of_forall fun φ => by
        rw [Real.norm_of_nonneg (abs_nonneg _), one_mul]
        linarith [Real.add_one_le_exp |latticeCenteredSquare n hL (S.C_a0 n) φ|])
    have hint_abs_ν : Integrable (fun p : TemperedField × ℝ => |p.2|) (ν n).toMeasure :=
      (integrable_map_measure continuous_snd.abs.aestronglyMeasurable
        (hpair_cont n).measurable.aemeasurable).mpr hint_abs
    refine ⟨hint_abs_ν, ?_⟩
    have hmap : ∫ p, |p.2| ∂(ν n).toMeasure =
        ∫ φ, |latticeCenteredSquare n hL (S.C_a0 n) φ| ∂(μb n) :=
      integral_map (hpair_cont n).measurable.aemeasurable
        continuous_snd.abs.aestronglyMeasurable
    rw [hmap]
    exact (integral_mono hint_abs hint_exp fun φ => by
      rw [one_mul]; linarith [Real.add_one_le_exp |latticeCenteredSquare n hL (S.C_a0 n) φ|]).trans (hC n hn)
  obtain ⟨φ_sub, J, hφ_mono, hJ_lim⟩ :=
    hStd.prokhorov_product ν (S.torusLaw k b) (hG.torus_mesh_weak_limit k hk b).1 hν_fst hν_abs
  -- Step 1: Exponential moments of |Q| under J via truncation + Monotone Convergence
  have hJ_exp_bound : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧
      Integrable (fun p : TemperedField × ℝ => Real.exp (A * |p.2|)) J.toMeasure ∧
      ∫ p : TemperedField × ℝ, Real.exp (A * |p.2|) ∂J.toMeasure ≤ C := by
    intro A hA
    obtain ⟨C, n₀, hC⟩ := hexp_lat A hA
    have hC_nn : 0 ≤ C := by
      haveI := hprob_b n₀
      exact (integral_nonneg fun _ => (Real.exp_pos _).le).trans (hC n₀ le_rfl)
    have htrunc : ∀ M : ℕ,
        ∫ p : TemperedField × ℝ, min (Real.exp (A * |p.2|)) (M : ℝ) ∂J.toMeasure ≤ C := by
      intro M
      let Ψ : BoundedContinuousFunction (TemperedField × ℝ) ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun p => min (Real.exp (A * |p.2|)) (M : ℝ),
            (Real.continuous_exp.comp (continuous_const.mul continuous_snd.abs)).min continuous_const⟩
          (M : ℝ) (fun p q => by
            have h1 : 0 ≤ min (Real.exp (A * |p.2|)) (M : ℝ) :=
              le_min (Real.exp_pos _).le (Nat.cast_nonneg M)
            have h2 : min (Real.exp (A * |p.2|)) (M : ℝ) ≤ (M : ℝ) := min_le_right _ _
            have h3 : 0 ≤ min (Real.exp (A * |q.2|)) (M : ℝ) :=
              le_min (Real.exp_pos _).le (Nat.cast_nonneg M)
            have h4 : min (Real.exp (A * |q.2|)) (M : ℝ) ≤ (M : ℝ) := min_le_right _ _
            change |min (Real.exp (A * |p.2|)) (M : ℝ) - min (Real.exp (A * |q.2|)) (M : ℝ)| ≤ (M : ℝ)
            rw [abs_le]; constructor <;> linarith)
      refine le_of_tendsto (hJ_lim Ψ) ?_
      filter_upwards [hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop n₀)] with j hj
      haveI := hprob_b (φ_sub j)
      have hmap : ∫ p, Ψ p ∂(ν (φ_sub j)).toMeasure =
          ∫ φ, min (Real.exp (A * |latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ|)) (M : ℝ)
            ∂(μb (φ_sub j)) :=
        integral_map (hpair_cont (φ_sub j)).measurable.aemeasurable Ψ.continuous.aestronglyMeasurable
      rw [hmap]
      have hint_exp := latticeGibbsMeasure_integrable_exp_abs_Q (φ_sub j) hL S.lam
        (1 + b + S.B_a (φ_sub j)) (S.C_a0 (φ_sub j)) A S.hlam
      have hQ_cont : Continuous (latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j))) := by
        unfold latticeCenteredSquare; fun_prop
      have hint_min : Integrable (fun φ =>
          min (Real.exp (A * |latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ|)) (M : ℝ))
          (μb (φ_sub j)) :=
        hint_exp.mono' ((Real.continuous_exp.comp (continuous_const.mul hQ_cont.abs)).min
          continuous_const).aestronglyMeasurable (Eventually.of_forall fun φ => by
          rw [Real.norm_of_nonneg (le_min (Real.exp_pos _).le (Nat.cast_nonneg M))]
          exact min_le_left _ _)
      exact (integral_mono hint_min hint_exp fun _ => min_le_left _ _).trans (hC (φ_sub j) hj)
    have hlint_le : ∫⁻ p : TemperedField × ℝ, ENNReal.ofReal (Real.exp (A * |p.2|)) ∂J.toMeasure ≤
        ENNReal.ofReal C := by
      have hsup : (fun p : TemperedField × ℝ => ENNReal.ofReal (Real.exp (A * |p.2|))) =
          fun p => ⨆ M : ℕ, ENNReal.ofReal (min (Real.exp (A * |p.2|)) (M : ℝ)) := by
        funext p
        refine le_antisymm ?_ (iSup_le fun M => ENNReal.ofReal_le_ofReal (min_le_left _ _))
        obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp (A * |p.2|))
        exact le_iSup_of_le M (by rw [min_eq_left hM])
      have hM_meas : ∀ M : ℕ,
          Measurable (fun p : TemperedField × ℝ => ENNReal.ofReal (min (Real.exp (A * |p.2|)) (M : ℝ))) :=
        fun M => ENNReal.continuous_ofReal.measurable.comp
          ((Real.continuous_exp.comp (continuous_const.mul continuous_snd.abs)).min
            continuous_const).measurable
      rw [hsup, lintegral_iSup hM_meas
        (fun M₁ M₂ hM p => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hM)))]
      refine iSup_le fun M => ?_
      have hint_M : Integrable (fun p : TemperedField × ℝ => min (Real.exp (A * |p.2|)) (M : ℝ))
          J.toMeasure :=
        Integrable.of_bound ((Real.continuous_exp.comp (continuous_const.mul continuous_snd.abs)).min
          continuous_const).aestronglyMeasurable (M : ℝ) (Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (le_min (Real.exp_pos _).le (Nat.cast_nonneg M))]
          exact min_le_right _ _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_M
        (Eventually.of_forall fun _ => le_min (Real.exp_pos _).le (Nat.cast_nonneg M))]
      exact ENNReal.ofReal_le_ofReal (htrunc M)
    have hint_J : Integrable (fun p : TemperedField × ℝ => Real.exp (A * |p.2|)) J.toMeasure := by
      refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_snd.abs)).aestronglyMeasurable, ?_⟩
      change ∫⁻ p, ‖Real.exp (A * |p.2|)‖ₑ ∂J.toMeasure < ⊤
      have heq : (fun p : TemperedField × ℝ => ‖Real.exp (A * |p.2|)‖ₑ) =
          fun p => ENNReal.ofReal (Real.exp (A * |p.2|)) := by
        funext p; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
      rw [heq]
      exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
    refine ⟨C, hC_nn, hint_J, ?_⟩
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_J
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    rw [← h1] at hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp hlint_le
  have hJ_exp : ∀ A : ℝ, 0 < A →
      Integrable (fun p : TemperedField × ℝ => Real.exp (A * |p.2|)) J.toMeasure :=
    fun A hA => (hJ_exp_bound A hA).choose_spec.2.1
  -- Step 2: Uniform integrability passage for Φ(X) * exp((b - m) Q / 2) along φ_sub
  have htilt_lim_bcf : ∀ (m : ℝ) (Φ : BoundedContinuousFunction TemperedField ℝ),
      Tendsto (fun j =>
        ∫ φ, Φ (latticeToField (φ_sub j) hL φ) *
            Real.exp (((b - m) / 2) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ)
          ∂(μb (φ_sub j)))
        atTop
        (𝓝 (∫ p : TemperedField × ℝ, Φ p.1 * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure)) := by
    intro m Φ
    let A : ℝ := |b - m| + 1
    have hA_pos : 0 < A := by dsimp [A]; positivity
    obtain ⟨C_lat, n₀, hC_lat⟩ := hexp_lat A hA_pos
    obtain ⟨C_J, hCJ_nn, hJ_expA, hCJ_le⟩ := hJ_exp_bound A hA_pos
    have hClat_nn : 0 ≤ C_lat := by
      haveI := hprob_b n₀
      exact (integral_nonneg fun _ => (Real.exp_pos _).le).trans (hC_lat n₀ le_rfl)
    obtain ⟨M_Φ, hMΦ_nn, hMΦ⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ ω : TemperedField, |Φ ω| ≤ M := by
      obtain ⟨C, hC⟩ := Φ.map_bounded'
      refine ⟨|Φ 0| + max C 0, by positivity, fun ω => ?_⟩
      have h1 : |Φ ω - Φ 0| ≤ C := by simpa [Real.dist_eq] using hC ω 0
      have h2 := abs_sub_abs_le_abs_sub (Φ ω) (Φ 0)
      linarith [le_max_left C 0]
    have htail_pt : ∀ (K : ℝ), 0 < K → ∀ q : ℝ,
        0 ≤ Real.exp ((b - m) * q / 2) - min (Real.exp ((b - m) * q / 2)) K ∧
        Real.exp ((b - m) * q / 2) - min (Real.exp ((b - m) * q / 2)) K ≤
          Real.exp (A * |q|) / K := by
      intro K hK q
      set y := Real.exp ((b - m) * q / 2)
      have hy_pos : 0 < y := Real.exp_pos _
      have hy_sq : y ^ 2 ≤ Real.exp (A * |q|) := by
        rw [sq, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (b - m) * q / 2 + (b - m) * q / 2 = (b - m) * q := by ring
        rw [h1]
        calc (b - m) * q ≤ |(b - m) * q| := le_abs_self _
          _ = |b - m| * |q| := abs_mul _ _
          _ ≤ (|b - m| + 1) * |q| := by nlinarith [abs_nonneg q]
      refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
      rcases le_or_gt y K with hyK | hKy
      · rw [min_eq_left hyK, sub_self]; positivity
      · rw [min_eq_right hKy.le]
        have h1 : y - K ≤ y := by linarith
        have h2 : y ≤ y ^ 2 / K := by
          rw [le_div_iff₀ hK, sq]; exact mul_le_mul_of_nonneg_left hKy.le hy_pos.le
        exact h1.trans (h2.trans (div_le_div_of_nonneg_right hy_sq hK.le))
    have hw_int_J : Integrable (fun p : TemperedField × ℝ => Φ p.1 * Real.exp ((b - m) * p.2 / 2))
        J.toMeasure := by
      refine (hJ_expA.const_mul M_Φ).mono'
        ((Φ.continuous.comp continuous_fst).mul
          (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp ((b - m) * p.2 / 2) ≤ Real.exp (A * |p.2|) := by
        refine Real.exp_le_exp.mpr ?_
        calc (b - m) * p.2 / 2 ≤ |(b - m) * p.2 / 2| := le_abs_self _
          _ = |b - m| * |p.2| / 2 := by rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ (|b - m| + 1) * |p.2| := by nlinarith [abs_nonneg (b - m), abs_nonneg p.2]
      exact mul_le_mul (hMΦ p.1) hexp_le (Real.exp_pos _).le hMΦ_nn
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K : ℝ := 3 * (M_Φ * (C_lat + C_J) + 1) / ε
    have hK_pos : 0 < K := by dsimp [K]; positivity
    let ΨK : BoundedContinuousFunction (TemperedField × ℝ) ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun p => Φ p.1 * min (Real.exp ((b - m) * p.2 / 2)) K,
          (Φ.continuous.comp continuous_fst).mul
            ((Real.continuous_exp.comp (by fun_prop)).min continuous_const)⟩
        (2 * (M_Φ * K)) (fun p q => by
          have hb1 : |Φ p.1 * min (Real.exp ((b - m) * p.2 / 2)) K| ≤ M_Φ * K := by
            rw [abs_mul, abs_of_nonneg (le_min (Real.exp_pos _).le hK_pos.le)]
            exact mul_le_mul (hMΦ p.1) (min_le_right _ _) (le_min (Real.exp_pos _).le hK_pos.le) hMΦ_nn
          have hb2 : |Φ q.1 * min (Real.exp ((b - m) * q.2 / 2)) K| ≤ M_Φ * K := by
            rw [abs_mul, abs_of_nonneg (le_min (Real.exp_pos _).le hK_pos.le)]
            exact mul_le_mul (hMΦ q.1) (min_le_right _ _) (le_min (Real.exp_pos _).le hK_pos.le) hMΦ_nn
          rw [Real.dist_eq]
          calc |Φ p.1 * min (Real.exp ((b - m) * p.2 / 2)) K -
                Φ q.1 * min (Real.exp ((b - m) * q.2 / 2)) K|
              ≤ |Φ p.1 * min (Real.exp ((b - m) * p.2 / 2)) K| +
                |Φ q.1 * min (Real.exp ((b - m) * q.2 / 2)) K| := abs_sub _ _
            _ ≤ M_Φ * K + M_Φ * K := add_le_add hb1 hb2
            _ = 2 * (M_Φ * K) := by ring)
    have hΨK_lim := Metric.tendsto_atTop.mp (hJ_lim ΨK) (ε / 3) (by positivity)
    obtain ⟨N₁, hN₁⟩ := hΨK_lim
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
      (hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop n₀))
    refine ⟨max N₁ N₂, fun j hj => ?_⟩
    have hj₁ : N₁ ≤ j := le_trans (le_max_left _ _) hj
    have hj₂ : n₀ ≤ φ_sub j := hN₂ j (le_trans (le_max_right _ _) hj)
    haveI := hprob_b (φ_sub j)
    have hmid : |∫ p, ΨK p ∂(ν (φ_sub j)).toMeasure - ∫ p, ΨK p ∂J.toMeasure| < ε / 3 := by
      simpa [Real.dist_eq] using hN₁ j hj₁
    have hmap_K : ∫ p, ΨK p ∂(ν (φ_sub j)).toMeasure =
        ∫ φ, Φ (latticeToField (φ_sub j) hL φ) *
          min (Real.exp ((b - m) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ / 2)) K
        ∂(μb (φ_sub j)) :=
      integral_map (hpair_cont (φ_sub j)).measurable.aemeasurable ΨK.continuous.aestronglyMeasurable
    have hint_J_K : Integrable (fun p : TemperedField × ℝ => ΨK p) J.toMeasure :=
      Integrable.of_bound ΨK.continuous.aestronglyMeasurable (M_Φ * K) (Eventually.of_forall fun p => by
        change ‖Φ p.1 * min (Real.exp ((b - m) * p.2 / 2)) K‖ ≤ M_Φ * K
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_min (Real.exp_pos _).le hK_pos.le)]
        exact mul_le_mul (hMΦ p.1) (min_le_right _ _) (le_min (Real.exp_pos _).le hK_pos.le) hMΦ_nn)
    have herr_J : |∫ p, Φ p.1 * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure -
        ∫ p, ΨK p ∂J.toMeasure| ≤ M_Φ * C_J / K := by
      rw [← integral_sub hw_int_J hint_J_K]
      calc |∫ p, (Φ p.1 * Real.exp ((b - m) * p.2 / 2) - ΨK p) ∂J.toMeasure|
          ≤ ∫ p, |Φ p.1 * Real.exp ((b - m) * p.2 / 2) - ΨK p| ∂J.toMeasure := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun p : TemperedField × ℝ => Φ p.1 * Real.exp ((b - m) * p.2 / 2) - ΨK p)
        _ ≤ ∫ p, (M_Φ / K) * Real.exp (A * |p.2|) ∂J.toMeasure := by
            refine integral_mono (hw_int_J.sub hint_J_K).abs (hJ_expA.const_mul _) fun p => ?_
            dsimp [ΨK]
            rw [← mul_sub, abs_mul, abs_of_nonneg (htail_pt K hK_pos p.2).1]
            calc |Φ p.1| * (Real.exp ((b - m) * p.2 / 2) - min (Real.exp ((b - m) * p.2 / 2)) K)
                ≤ M_Φ * (Real.exp (A * |p.2|) / K) :=
                  mul_le_mul (hMΦ p.1) (htail_pt K hK_pos p.2).2 (htail_pt K hK_pos p.2).1 hMΦ_nn
              _ = M_Φ / K * Real.exp (A * |p.2|) := by ring
        _ = (M_Φ / K) * ∫ p, Real.exp (A * |p.2|) ∂J.toMeasure := integral_const_mul _ _
        _ ≤ (M_Φ / K) * C_J := mul_le_mul_of_nonneg_left hCJ_le (by positivity)
        _ = M_Φ * C_J / K := by ring
    have hint_latA := latticeGibbsMeasure_integrable_exp_abs_Q (φ_sub j) hL S.lam
      (1 + b + S.B_a (φ_sub j)) (S.C_a0 (φ_sub j)) A S.hlam
    have hQ_cont_j : Continuous (latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j))) := by
      unfold latticeCenteredSquare; fun_prop
    have hlf_cont_j : Continuous (latticeToField (φ_sub j) hL) := by
      unfold latticeToField; fun_prop
    have hint_lat_full : Integrable (fun φ =>
        Φ (latticeToField (φ_sub j) hL φ) *
          Real.exp ((b - m) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ / 2))
        (μb (φ_sub j)) := by
      refine (hint_latA.const_mul M_Φ).mono'
        ((Φ.continuous.comp hlf_cont_j).mul
          (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
        (Eventually.of_forall fun φ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp ((b - m) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ / 2) ≤
          Real.exp (A * |latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ|) := by
        refine Real.exp_le_exp.mpr ?_
        calc (b - m) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ / 2
            ≤ |(b - m) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ / 2| := le_abs_self _
          _ = |b - m| * |latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ| / 2 := by
              rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ A * |latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ| := by
              dsimp [A]; nlinarith [abs_nonneg (b - m), abs_nonneg (latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ)]
      exact mul_le_mul (hMΦ _) hexp_le (Real.exp_pos _).le hMΦ_nn
    have hint_lat_K : Integrable (fun φ =>
        Φ (latticeToField (φ_sub j) hL φ) *
          min (Real.exp ((b - m) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ / 2)) K)
        (μb (φ_sub j)) :=
      Integrable.of_bound ((Φ.continuous.comp hlf_cont_j).mul
        ((Real.continuous_exp.comp (by fun_prop)).min continuous_const)).aestronglyMeasurable
        (M_Φ * K) (Eventually.of_forall fun φ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_min (Real.exp_pos _).le hK_pos.le)]
          exact mul_le_mul (hMΦ _) (min_le_right _ _) (le_min (Real.exp_pos _).le hK_pos.le) hMΦ_nn)
    have herr_lat : |∫ φ, Φ (latticeToField (φ_sub j) hL φ) *
          Real.exp (((b - m) / 2) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ) ∂(μb (φ_sub j)) -
        ∫ p, ΨK p ∂(ν (φ_sub j)).toMeasure| ≤ M_Φ * C_lat / K := by
      have harg : (fun φ => Φ (latticeToField (φ_sub j) hL φ) *
            Real.exp (((b - m) / 2) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ)) =
          fun φ => Φ (latticeToField (φ_sub j) hL φ) *
            Real.exp ((b - m) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ / 2) := by
        funext φ; congr 2; ring
      rw [harg, hmap_K, ← integral_sub hint_lat_full hint_lat_K]
      calc |∫ φ, (Φ (latticeToField (φ_sub j) hL φ) *
              Real.exp ((b - m) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ / 2) -
            Φ (latticeToField (φ_sub j) hL φ) *
              min (Real.exp ((b - m) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ / 2)) K)
              ∂(μb (φ_sub j))|
          ≤ ∫ φ, |Φ (latticeToField (φ_sub j) hL φ) *
              Real.exp ((b - m) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ / 2) -
            Φ (latticeToField (φ_sub j) hL φ) *
              min (Real.exp ((b - m) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ / 2)) K|
              ∂(μb (φ_sub j)) := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun φ => Φ (latticeToField (φ_sub j) hL φ) *
                Real.exp ((b - m) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ / 2) -
              Φ (latticeToField (φ_sub j) hL φ) *
                min (Real.exp ((b - m) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ / 2)) K)
        _ ≤ ∫ φ, (M_Φ / K) * Real.exp (A * |latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ|)
              ∂(μb (φ_sub j)) := by
            refine integral_mono (hint_lat_full.sub hint_lat_K).abs (hint_latA.const_mul _) fun φ => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (htail_pt K hK_pos _).1]
            calc |Φ _| * (Real.exp _ - min (Real.exp _) K)
                ≤ M_Φ * (Real.exp (A * |latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ|) / K) :=
                  mul_le_mul (hMΦ _) (htail_pt K hK_pos _).2 (htail_pt K hK_pos _).1 hMΦ_nn
              _ = M_Φ / K * Real.exp (A * |latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ|) := by ring
        _ = (M_Φ / K) * ∫ φ, Real.exp (A * |latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ|)
              ∂(μb (φ_sub j)) := integral_const_mul _ _
        _ ≤ (M_Φ / K) * C_lat := mul_le_mul_of_nonneg_left (hC_lat (φ_sub j) hj₂) (by positivity)
        _ = M_Φ * C_lat / K := by ring
    have hsum_K : M_Φ * C_lat / K + M_Φ * C_J / K < ε / 3 := by
      have h1 : M_Φ * C_lat / K + M_Φ * C_J / K = M_Φ * (C_lat + C_J) / K := by ring
      rw [h1, div_lt_iff₀ hK_pos]
      have h2 : ε / 3 * K = M_Φ * (C_lat + C_J) + 1 := by
        dsimp [K]; field_simp
      linarith
    rw [Real.dist_eq]
    have htri : |∫ φ, Φ (latticeToField (φ_sub j) hL φ) *
          Real.exp (((b - m) / 2) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ) ∂(μb (φ_sub j)) -
        ∫ p, Φ p.1 * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure| ≤
      |∫ φ, Φ (latticeToField (φ_sub j) hL φ) *
          Real.exp (((b - m) / 2) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ) ∂(μb (φ_sub j)) -
        ∫ p, ΨK p ∂(ν (φ_sub j)).toMeasure| +
      |∫ p, ΨK p ∂(ν (φ_sub j)).toMeasure - ∫ p, ΨK p ∂J.toMeasure| +
      |∫ p, Φ p.1 * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure - ∫ p, ΨK p ∂J.toMeasure| := by
      have hsplit : ∀ a₁ a₂ a₃ a₄ : ℝ, a₁ - a₄ = (a₁ - a₂) + (a₂ - a₃) + (a₃ - a₄) := fun _ _ _ _ => by ring
      rw [hsplit _ (∫ p, ΨK p ∂(ν (φ_sub j)).toMeasure) (∫ p, ΨK p ∂J.toMeasure)]
      calc |(∫ φ, _ ∂(μb (φ_sub j)) - ∫ p, ΨK p ∂(ν (φ_sub j)).toMeasure) +
              (∫ p, ΨK p ∂(ν (φ_sub j)).toMeasure - ∫ p, ΨK p ∂J.toMeasure) +
              (∫ p, ΨK p ∂J.toMeasure - ∫ p, Φ p.1 * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure)|
          ≤ |(∫ φ, _ ∂(μb (φ_sub j)) - ∫ p, ΨK p ∂(ν (φ_sub j)).toMeasure) +
              (∫ p, ΨK p ∂(ν (φ_sub j)).toMeasure - ∫ p, ΨK p ∂J.toMeasure)| +
            |∫ p, ΨK p ∂J.toMeasure - ∫ p, Φ p.1 * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure| := abs_add_le _ _
        _ ≤ |∫ φ, _ ∂(μb (φ_sub j)) - ∫ p, ΨK p ∂(ν (φ_sub j)).toMeasure| +
            |∫ p, ΨK p ∂(ν (φ_sub j)).toMeasure - ∫ p, ΨK p ∂J.toMeasure| +
            |∫ p, Φ p.1 * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure - ∫ p, ΨK p ∂J.toMeasure| :=
            add_le_add (abs_add_le _ _) (abs_sub_comm _ _).le
    linarith
  -- Step 3: Measure equality S.torusLaw k m = tilted fst-marginal of J for every real m
  have htilt_meas : ∀ m : ℝ,
      let w : TemperedField × ℝ → ℝ := fun p => Real.exp ((b - m) * p.2 / 2)
      let Z : ℝ := ∫ p, w p ∂J.toMeasure
      (0 < Z) ∧
      (S.torusLaw k m).toMeasure =
        ((ENNReal.ofReal Z)⁻¹ • (J.toMeasure.withDensity (fun p => ENNReal.ofReal (w p)))).map Prod.fst := by
    intro m
    let w : TemperedField × ℝ → ℝ := fun p => Real.exp ((b - m) * p.2 / 2)
    have hw_cont : Continuous w := Real.continuous_exp.comp (by fun_prop)
    have hw_int : Integrable w J.toMeasure := by
      refine (hJ_exp (|b - m| + 1) (by positivity)).mono' hw_cont.aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      calc (b - m) * p.2 / 2 ≤ |(b - m) * p.2 / 2| := le_abs_self _
        _ = |b - m| * |p.2| / 2 := by rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (|b - m| + 1) * |p.2| := by nlinarith [abs_nonneg (b - m), abs_nonneg p.2]
    let Z : ℝ := ∫ p, w p ∂J.toMeasure
    have hZ_pos : 0 < Z := by
      refine (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        hw_int).mpr ?_
      have hsupp : Function.support w = univ := by ext p; simp [w, (Real.exp_pos _).ne']
      rw [hsupp, measure_univ]; exact zero_lt_one
    have hZ_lint : ENNReal.ofReal Z = ∫⁻ p, ENNReal.ofReal (w p) ∂J.toMeasure :=
      ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    let μ_wd : Measure (TemperedField × ℝ) :=
      (ENNReal.ofReal Z)⁻¹ • J.toMeasure.withDensity (fun p => ENNReal.ofReal (w p))
    haveI : IsProbabilityMeasure μ_wd := ⟨by
      dsimp [μ_wd]
      rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, ← hZ_lint]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ_pos).ne' ENNReal.ofReal_ne_top⟩
    let μ_tilt : FieldLaw :=
      ⟨μ_wd.map Prod.fst,
        ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
    have hEq_bcf : ∀ Φ : BoundedContinuousFunction TemperedField ℝ,
        ∫ ω, Φ ω ∂μ_tilt.toMeasure = ∫ ω, Φ ω ∂(S.torusLaw k m).toMeasure := by
      intro Φ
      have hlhs : ∫ ω, Φ ω ∂μ_tilt.toMeasure =
          (∫ p, Φ p.1 * w p ∂J.toMeasure) / Z := by
        change ∫ ω, Φ ω ∂(μ_wd.map Prod.fst) = _
        rw [integral_map measurable_fst.aemeasurable Φ.continuous.aestronglyMeasurable]
        dsimp [μ_wd]
        have hw_ofReal_meas : Measurable (fun p : TemperedField × ℝ => ENNReal.ofReal (w p)) :=
          ENNReal.continuous_ofReal.measurable.comp hw_cont.measurable
        rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ_pos.le, smul_eq_mul,
          integral_withDensity_eq_integral_toReal_smul hw_ofReal_meas
            (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        have hcongr : (fun p : TemperedField × ℝ => (ENNReal.ofReal (w p)).toReal • Φ p.1) =
            fun p => Φ p.1 * w p := by
          funext p; rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
        rw [hcongr, div_eq_inv_mul]
      rw [hlhs]
      have hlim_rhs : Tendsto (fun j =>
          ∫ φ, Φ (latticeToField (φ_sub j) hL φ)
            ∂(latticeGibbsMeasure (φ_sub j) hL S.lam (1 + m + S.B_a (φ_sub j))))
          atTop (𝓝 (∫ ω, Φ ω ∂(S.torusLaw k m).toMeasure)) :=
        ((hG.torus_mesh_weak_limit k hk m).2 Φ).comp hφ_mono.tendsto_atTop
      have hlim_num := htilt_lim_bcf m Φ
      have hlim_den : Tendsto (fun j =>
          ∫ φ, Real.exp (((b - m) / 2) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ)
            ∂(μb (φ_sub j)))
          atTop (𝓝 Z) := by
        simpa [Z, w] using htilt_lim_bcf m (BoundedContinuousFunction.const TemperedField (1 : ℝ))
      have hlim_div := hlim_num.div hlim_den hZ_pos.ne'
      have hlat_eq : ∀ j,
          ∫ φ, Φ (latticeToField (φ_sub j) hL φ)
            ∂(latticeGibbsMeasure (φ_sub j) hL S.lam (1 + m + S.B_a (φ_sub j))) =
          (∫ φ, Φ (latticeToField (φ_sub j) hL φ) *
              Real.exp (((b - m) / 2) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ)
            ∂(μb (φ_sub j))) /
          (∫ φ, Real.exp (((b - m) / 2) * latticeCenteredSquare (φ_sub j) hL (S.C_a0 (φ_sub j)) φ)
            ∂(μb (φ_sub j))) := by
        intro j
        obtain ⟨C, hC⟩ := Φ.map_bounded'
        have hlf_c : Continuous (latticeToField (φ_sub j) hL) := by
          unfold latticeToField; fun_prop
        have h1 := latticeGibbsMeasure_tilt_integral (φ_sub j) hL S.lam
          (1 + b + S.B_a (φ_sub j)) (1 + m + S.B_a (φ_sub j)) (S.C_a0 (φ_sub j)) S.hlam
          (fun φ => Φ (latticeToField (φ_sub j) hL φ))
          (Φ.continuous.comp hlf_c).aestronglyMeasurable (|Φ 0| + max C 0) (fun φ => by
            have h1 : |Φ (latticeToField (φ_sub j) hL φ) - Φ 0| ≤ C := by
              simpa [Real.dist_eq] using hC (latticeToField (φ_sub j) hL φ) 0
            have h2 := abs_sub_abs_le_abs_sub (Φ (latticeToField (φ_sub j) hL φ)) (Φ 0)
            linarith [le_max_left C 0])
        have hdiff_b : 1 + b + S.B_a (φ_sub j) - (1 + m + S.B_a (φ_sub j)) = b - m := by ring
        simpa only [hdiff_b] using h1
      simp_rw [hlat_eq] at hlim_rhs
      exact tendsto_nhds_unique hlim_div hlim_rhs
    have hEq_law : μ_tilt = S.torusLaw k m :=
      fieldLaw_eq_of_tight_of_forall_bcf_eq (hG.torus_mesh_weak_limit k hk m).1 hEq_bcf
    exact ⟨hZ_pos, (congr_arg ProbabilityMeasure.toMeasure hEq_law).symm⟩
  refine ⟨J, ?_, hJ_exp, ?_⟩
  · obtain ⟨_, hEq_b⟩ := htilt_meas b
    have hw1 : (fun p : TemperedField × ℝ => ENNReal.ofReal (Real.exp ((b - b) * p.2 / 2))) = 1 := by
      funext p; simp
    have hw1r : (fun p : TemperedField × ℝ => Real.exp ((b - b) * p.2 / 2)) = fun _ => (1 : ℝ) := by
      funext p; simp
    simp only [hw1, hw1r, integral_const, probReal_univ, one_smul, ENNReal.ofReal_one, inv_one,
      withDensity_one] at hEq_b
    exact hEq_b.symm
  · intro m G hG_meas _
    obtain ⟨hZ_pos, hEq_m⟩ := htilt_meas m
    rw [hEq_m]
    let w : TemperedField × ℝ → ℝ := fun p => Real.exp ((b - m) * p.2 / 2)
    have hw_cont : Continuous w := Real.continuous_exp.comp (by fun_prop)
    have hw_ofReal_meas : Measurable (fun p : TemperedField × ℝ => ENNReal.ofReal (w p)) :=
      ENNReal.continuous_ofReal.measurable.comp hw_cont.measurable
    rw [integral_map measurable_fst.aemeasurable hG_meas.aestronglyMeasurable,
      integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ_pos.le, smul_eq_mul,
      integral_withDensity_eq_integral_toReal_smul hw_ofReal_meas
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcongr : (fun p : TemperedField × ℝ => (ENNReal.ofReal (w p)).toReal • G p.1) =
        fun p => G p.1 * w p := by
      funext p; rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
    rw [hcongr, div_eq_inv_mul]

/-- Pointwise entire power-series representation of `hG.condKernel D m · F` under `π_b`. -/
private lemma exists_condKernel_entire_rep
    (S : Phi4Setup) (hG : Goel287Inputs S) (hStd : StandardAnalysisInputs)
    (b : ℝ) (hb : hG.b_high ≤ b) (D : hG.Domain) (T' : EuclideanMotion)
    (F : TemperedField → ℝ) (hF : hG.IsInteriorTest D F) :
    letI : MeasurableSpace (hG.TraceSpace D) := hG.traceMeas D
    let μ_b := (S.torusLaw (hG.domEnclosing D T') b).toMeasure
    let π_b := μ_b.map (hG.traceMap D)
    ∃ (numC denC : hG.TraceSpace D → ℂ → ℂ),
      (∀ᵐ s ∂π_b, AnalyticOnNhd ℂ (numC s) univ ∧ AnalyticOnNhd ℂ (denC s) univ) ∧
      (∀ m : ℝ,
        (∀ᵐ s ∂π_b, 0 < (denC s (m : ℂ)).re) ∧
        (∀ᵐ s ∂π_b,
          (hG.condKernel D m s F : ℂ) * denC s (m : ℂ) = numC s (m : ℂ))) ∧
      (∀ m : ℝ, ∀ E : Set TemperedField, MeasurableSet E →
        ((S.torusLaw (hG.domEnclosing D T') m).toMeasure E = 0 ↔ μ_b E = 0)) := by
  letI : MeasurableSpace (hG.TraceSpace D) := hG.traceMeas D
  let L := hG.domEnclosing D T'
  let μ_b := (S.torusLaw L b).toMeasure
  let π_b := μ_b.map (hG.traceMap D)
  haveI : IsProbabilityMeasure π_b :=
    ⟨by rw [Measure.map_apply (hG.traceMap_measurable D) MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  obtain ⟨J, hJ_fst, hJ_exp, hJ_tilt⟩ :=
    torus_joint_limit_and_tilt S hG hStd b hb L (hG.hdomEnclosing D T')
  obtain ⟨MF, hMF⟩ := hG.interiorTest_bounded D F hF
  have hMF_nn : 0 ≤ MF := le_trans (abs_nonneg _) (hMF 0)
  have hF_meas : Measurable F := hG.interiorTest_measurable D F hF
  let π_J : TemperedField × ℝ → hG.TraceSpace D := fun p => hG.traceMap D p.1
  have hπJ_meas : Measurable π_J := (hG.traceMap_measurable D).comp measurable_fst
  have hJ_map : J.toMeasure.map π_J = π_b := by
    change J.toMeasure.map ((hG.traceMap D) ∘ Prod.fst) = μ_b.map (hG.traceMap D)
    rw [← Measure.map_map (hG.traceMap_measurable D) measurable_fst, hJ_fst]
  have hpow_memLp : ∀ k : ℕ, MemLp (fun p : TemperedField × ℝ => p.2 ^ k) 2 J.toMeasure := by
    intro k
    have hmeas : AEStronglyMeasurable (fun p : TemperedField × ℝ => p.2 ^ k) J.toMeasure :=
      (continuous_snd.pow k).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
    have hint := (hJ_exp 2 (by norm_num)).const_mul ((2 * k).factorial : ℝ)
    refine hint.mono' ((continuous_snd.pow k).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : (p.2 ^ k) ^ 2 = |p.2| ^ (2 * k) := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← sq_abs, ← pow_mul]
    rw [h1]
    have h2 := abs_pow_div_factorial_le_exp p.2 (2 * k)
    have hfac : (0 : ℝ) < ((2 * k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h3 : |p.2| ^ (2 * k) ≤ Real.exp |p.2| * ((2 * k).factorial : ℝ) :=
      (div_le_iff₀ hfac).mp h2
    have h4 : Real.exp |p.2| ≤ Real.exp (2 * |p.2|) :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg p.2])
    nlinarith
  have hFpow_memLp : ∀ k : ℕ, MemLp (fun p : TemperedField × ℝ => F p.1 * p.2 ^ k) 2 J.toMeasure := by
    intro k
    refine (memLp_two_iff_integrable_sq
      ((hF_meas.comp measurable_fst).aestronglyMeasurable.mul
        (continuous_snd.pow k).aestronglyMeasurable)).mpr ?_
    have hsq := ((memLp_two_iff_integrable_sq (continuous_snd.pow k).aestronglyMeasurable).mp
      (hpow_memLp k)).const_mul (MF ^ 2)
    refine hsq.mono'
      (((hF_meas.comp measurable_fst).aestronglyMeasurable.mul
        (continuous_snd.pow k).aestronglyMeasurable).pow 2)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (F p.1 * p.2 ^ k) ^ 2 ≤ MF ^ 2 * (p.2 ^ k) ^ 2
    rw [mul_pow]
    have hFp : (F p.1) ^ 2 ≤ MF ^ 2 := by
      rw [← sq_abs (F p.1)]
      exact sq_le_sq' (by linarith [abs_nonneg (F p.1), hMF p.1]) (hMF p.1)
    exact mul_le_mul_of_nonneg_right hFp (sq_nonneg _)
  have hex_num : ∀ k : ℕ, ∃ h : hG.TraceSpace D → ℝ,
      StronglyMeasurable h ∧ Integrable h π_b ∧
      (∀ E : Set (hG.TraceSpace D), MeasurableSet E →
        ∫ s in E, h s ∂π_b = ∫ p in π_J ⁻¹' E, F p.1 * p.2 ^ k ∂J.toMeasure) ∧
      ∫ s, |h s| ∂π_b ≤ ∫ p, |F p.1 * p.2 ^ k| ∂J.toMeasure := fun k => by
    simpa only [hJ_map] using exists_condExp_push hπJ_meas (hFpow_memLp k)
  have hex_den : ∀ k : ℕ, ∃ h : hG.TraceSpace D → ℝ,
      StronglyMeasurable h ∧ Integrable h π_b ∧
      (∀ E : Set (hG.TraceSpace D), MeasurableSet E →
        ∫ s in E, h s ∂π_b = ∫ p in π_J ⁻¹' E, p.2 ^ k ∂J.toMeasure) ∧
      ∫ s, |h s| ∂π_b ≤ ∫ p, |p.2 ^ k| ∂J.toMeasure := fun k => by
    simpa only [hJ_map] using exists_condExp_push hπJ_meas (hpow_memLp k)
  choose a_num ha_num_sm ha_num_int ha_num_set ha_num_L1 using hex_num
  choose a_den ha_den_sm ha_den_int ha_den_set ha_den_L1 using hex_den
  have hterm_summ_num : ∀ R : ℕ,
      Summable (fun k : ℕ => ∫ s, ((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_num k s| ∂π_b) := by
    intro R
    have hdom : Summable (fun k : ℕ =>
        ∫ p : TemperedField × ℝ,
          MF * (((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ)) ∂J.toMeasure) := by
      have hnn : ∀ k, 0 ≤ ∫ p : TemperedField × ℝ,
          MF * (((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ)) ∂J.toMeasure :=
        fun k => integral_nonneg fun _ => by positivity
      rw [summable_iff_tsum_ofReal_ne_top hnn]
      have htsum_eq : ∑' k : ℕ, ENNReal.ofReal
          (∫ p : TemperedField × ℝ, MF * (((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ)) ∂J.toMeasure) =
          ∑' k : ℕ, ∫⁻ p : TemperedField × ℝ,
            ENNReal.ofReal (MF * (((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ))) ∂J.toMeasure := by
        refine tsum_congr fun k => ?_
        have hint_k : Integrable (fun p : TemperedField × ℝ =>
            MF * (((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ))) J.toMeasure :=
          (((hpow_memLp k).integrable one_le_two).abs.const_mul
            (MF * ((R : ℝ) ^ k / (k.factorial : ℝ)))).congr (Eventually.of_forall fun p => by
            dsimp only; rw [abs_pow, mul_pow]; ring)
        exact ofReal_integral_eq_lintegral_ofReal hint_k (Eventually.of_forall fun _ => by positivity)
      rw [htsum_eq]
      have hmeas_k : ∀ k : ℕ, AEMeasurable (fun p : TemperedField × ℝ =>
          ENNReal.ofReal (MF * (((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ)))) J.toMeasure := fun k =>
        (ENNReal.continuous_ofReal.comp
          (continuous_const.mul (((continuous_const.mul continuous_snd.abs).pow k).div_const _))).measurable.aemeasurable
      rw [← lintegral_tsum hmeas_k]
      have hle : ∫⁻ p : TemperedField × ℝ,
          ∑' k : ℕ, ENNReal.ofReal (MF * (((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ))) ∂J.toMeasure ≤
          ∫⁻ p : TemperedField × ℝ, ENNReal.ofReal (MF * Real.exp (((R : ℝ) + 1) * |p.2|)) ∂J.toMeasure := by
        refine lintegral_mono fun p => ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          ((Real.summable_pow_div_factorial ((R : ℝ) * |p.2|)).mul_left MF)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_left, ← real_exp_eq_tsum_div]
        gcongr; nlinarith [abs_nonneg p.2]
      have hfin : ∫⁻ p : TemperedField × ℝ,
          ENNReal.ofReal (MF * Real.exp (((R : ℝ) + 1) * |p.2|)) ∂J.toMeasure ≠ ⊤ := by
        have hint_e := (hJ_exp ((R : ℝ) + 1) (by positivity)).const_mul MF
        rw [← ofReal_integral_eq_lintegral_ofReal hint_e (Eventually.of_forall fun _ => by positivity)]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hfin hle
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => by positivity) (fun k => ?_) hdom
    rw [integral_const_mul]
    calc ((R : ℝ) ^ k / (k.factorial : ℝ)) * ∫ s, |a_num k s| ∂π_b
        ≤ ((R : ℝ) ^ k / (k.factorial : ℝ)) * ∫ p, |F p.1 * p.2 ^ k| ∂J.toMeasure :=
          mul_le_mul_of_nonneg_left (ha_num_L1 k) (by positivity)
      _ = ∫ p, ((R : ℝ) ^ k / (k.factorial : ℝ)) * |F p.1 * p.2 ^ k| ∂J.toMeasure :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ p, MF * (((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ)) ∂J.toMeasure := by
          refine integral_mono (((hFpow_memLp k).integrable one_le_two).abs.const_mul _) ?_ fun p => ?_
          · exact (((hpow_memLp k).integrable one_le_two).abs.const_mul
              (MF * ((R : ℝ) ^ k / (k.factorial : ℝ)))).congr (Eventually.of_forall fun p => by
              dsimp only; rw [abs_pow, mul_pow]; ring)
          · rw [abs_mul, abs_pow, mul_pow]
            have hFp : |F p.1| ≤ MF := hMF p.1
            have hfac : 0 ≤ (R : ℝ) ^ k / (k.factorial : ℝ) := by positivity
            have hp_nn : 0 ≤ |p.2| ^ k := by positivity
            calc ((R : ℝ) ^ k / (k.factorial : ℝ)) * (|F p.1| * |p.2| ^ k)
                ≤ ((R : ℝ) ^ k / (k.factorial : ℝ)) * (MF * |p.2| ^ k) := by gcongr
              _ = MF * ((R : ℝ) ^ k * |p.2| ^ k / (k.factorial : ℝ)) := by ring
  have hterm_summ_den : ∀ R : ℕ,
      Summable (fun k : ℕ => ∫ s, ((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_den k s| ∂π_b) := by
    intro R
    have hdom : Summable (fun k : ℕ =>
        ∫ p : TemperedField × ℝ,
          (((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ)) ∂J.toMeasure) := by
      have hnn : ∀ k, 0 ≤ ∫ p : TemperedField × ℝ,
          (((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ)) ∂J.toMeasure :=
        fun k => integral_nonneg fun _ => by positivity
      rw [summable_iff_tsum_ofReal_ne_top hnn]
      have htsum_eq : ∑' k : ℕ, ENNReal.ofReal
          (∫ p : TemperedField × ℝ, (((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ)) ∂J.toMeasure) =
          ∑' k : ℕ, ∫⁻ p : TemperedField × ℝ,
            ENNReal.ofReal ((((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ))) ∂J.toMeasure := by
        refine tsum_congr fun k => ?_
        have hint_k : Integrable (fun p : TemperedField × ℝ =>
            (((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ))) J.toMeasure :=
          (((hpow_memLp k).integrable one_le_two).abs.const_mul
            ((R : ℝ) ^ k / (k.factorial : ℝ))).congr (Eventually.of_forall fun p => by
            dsimp only; rw [abs_pow, mul_pow]; ring)
        exact ofReal_integral_eq_lintegral_ofReal hint_k (Eventually.of_forall fun _ => by positivity)
      rw [htsum_eq]
      have hmeas_k : ∀ k : ℕ, AEMeasurable (fun p : TemperedField × ℝ =>
          ENNReal.ofReal ((((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ)))) J.toMeasure := fun k =>
        (ENNReal.continuous_ofReal.comp
          (((continuous_const.mul continuous_snd.abs).pow k).div_const _)).measurable.aemeasurable
      rw [← lintegral_tsum hmeas_k]
      have hle : ∫⁻ p : TemperedField × ℝ,
          ∑' k : ℕ, ENNReal.ofReal ((((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ))) ∂J.toMeasure ≤
          ∫⁻ p : TemperedField × ℝ, ENNReal.ofReal (Real.exp (((R : ℝ) + 1) * |p.2|)) ∂J.toMeasure := by
        refine lintegral_mono fun p => ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          (Real.summable_pow_div_factorial ((R : ℝ) * |p.2|))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← real_exp_eq_tsum_div]
        exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg p.2])
      have hfin : ∫⁻ p : TemperedField × ℝ,
          ENNReal.ofReal (Real.exp (((R : ℝ) + 1) * |p.2|)) ∂J.toMeasure ≠ ⊤ := by
        have hint_e := hJ_exp ((R : ℝ) + 1) (by positivity)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_e (Eventually.of_forall fun _ => by positivity)]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hfin hle
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => by positivity) (fun k => ?_) hdom
    rw [integral_const_mul]
    calc ((R : ℝ) ^ k / (k.factorial : ℝ)) * ∫ s, |a_den k s| ∂π_b
        ≤ ((R : ℝ) ^ k / (k.factorial : ℝ)) * ∫ p, |p.2 ^ k| ∂J.toMeasure :=
          mul_le_mul_of_nonneg_left (ha_den_L1 k) (by positivity)
      _ = ∫ p, ((R : ℝ) ^ k / (k.factorial : ℝ)) * |p.2 ^ k| ∂J.toMeasure :=
          (integral_const_mul _ _).symm
      _ = ∫ p, (((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ)) ∂J.toMeasure := by
          congr 1; funext p; rw [abs_pow, mul_pow]; ring
  have hae_summ_num : ∀ᵐ s ∂π_b, ∀ R : ℕ,
      Summable (fun k : ℕ => ((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_num k s|) := by
    rw [ae_all_iff]
    intro R
    have hmeas_k : ∀ k : ℕ, Measurable (fun s =>
        ENNReal.ofReal (((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_num k s|)) := fun k =>
      ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul (continuous_abs.measurable.comp (ha_num_sm k).measurable))
    have hlint_fin : ∫⁻ s, ∑' k : ℕ,
        ENNReal.ofReal (((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_num k s|) ∂π_b < ⊤ := by
      rw [lintegral_tsum fun k => (hmeas_k k).aemeasurable]
      have htsum_eq : ∑' k : ℕ, ∫⁻ s,
          ENNReal.ofReal (((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_num k s|) ∂π_b =
          ∑' k : ℕ, ENNReal.ofReal (∫ s, ((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_num k s| ∂π_b) := by
        refine tsum_congr fun k => ?_
        have hint_k : Integrable (fun s => ((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_num k s|) π_b :=
          (ha_num_int k).abs.const_mul _
        exact (ofReal_integral_eq_lintegral_ofReal hint_k (Eventually.of_forall fun _ => by positivity)).symm
      rw [htsum_eq, lt_top_iff_ne_top]
      exact (summable_iff_tsum_ofReal_ne_top fun k => integral_nonneg fun _ => by positivity).mp
        (hterm_summ_num R)
    filter_upwards [ae_lt_top (Measurable.tsum hmeas_k) hlint_fin.ne] with s hs
    exact (summable_iff_tsum_ofReal_ne_top fun k => by positivity).mpr hs.ne
  have hae_summ_den : ∀ᵐ s ∂π_b, ∀ R : ℕ,
      Summable (fun k : ℕ => ((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_den k s|) := by
    rw [ae_all_iff]
    intro R
    have hmeas_k : ∀ k : ℕ, Measurable (fun s =>
        ENNReal.ofReal (((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_den k s|)) := fun k =>
      ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul (continuous_abs.measurable.comp (ha_den_sm k).measurable))
    have hlint_fin : ∫⁻ s, ∑' k : ℕ,
        ENNReal.ofReal (((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_den k s|) ∂π_b < ⊤ := by
      rw [lintegral_tsum fun k => (hmeas_k k).aemeasurable]
      have htsum_eq : ∑' k : ℕ, ∫⁻ s,
          ENNReal.ofReal (((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_den k s|) ∂π_b =
          ∑' k : ℕ, ENNReal.ofReal (∫ s, ((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_den k s| ∂π_b) := by
        refine tsum_congr fun k => ?_
        have hint_k : Integrable (fun s => ((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_den k s|) π_b :=
          (ha_den_int k).abs.const_mul _
        exact (ofReal_integral_eq_lintegral_ofReal hint_k (Eventually.of_forall fun _ => by positivity)).symm
      rw [htsum_eq, lt_top_iff_ne_top]
      exact (summable_iff_tsum_ofReal_ne_top fun k => integral_nonneg fun _ => by positivity).mp
        (hterm_summ_den R)
    filter_upwards [ae_lt_top (Measurable.tsum hmeas_k) hlint_fin.ne] with s hs
    exact (summable_iff_tsum_ofReal_ne_top fun k => by positivity).mpr hs.ne
  let numC : hG.TraceSpace D → ℂ → ℂ := fun s z =>
    ∑' k : ℕ, (((b - z) / 2) ^ k / (k.factorial : ℂ)) * (a_num k s : ℂ)
  let denC : hG.TraceSpace D → ℂ → ℂ := fun s z =>
    ∑' k : ℕ, (((b - z) / 2) ^ k / (k.factorial : ℂ)) * (a_den k s : ℂ)
  let numR : hG.TraceSpace D → ℝ → ℝ := fun s m =>
    ∑' k : ℕ, (((b - m) / 2) ^ k / (k.factorial : ℝ)) * a_num k s
  let denR : hG.TraceSpace D → ℝ → ℝ := fun s m =>
    ∑' k : ℕ, (((b - m) / 2) ^ k / (k.factorial : ℝ)) * a_den k s
  have hnumC_real : ∀ s (m : ℝ), numC s (m : ℂ) = (numR s m : ℂ) := by
    intro s m; dsimp [numC, numR]; rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_; push_cast; ring
  have hdenC_real : ∀ s (m : ℝ), denC s (m : ℂ) = (denR s m : ℂ) := by
    intro s m; dsimp [denC, denR]; rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_; push_cast; ring
  refine ⟨numC, denC, ?_, ?_, fun m E hE =>
    torusLaw_ae_iff_of_tilt (μ_m := (S.torusLaw L m).toMeasure) (E := E) hJ_fst hJ_exp (hJ_tilt m) hE⟩
  · filter_upwards [hae_summ_num, hae_summ_den] with s hsn hsd
    exact ⟨analyticOnNhd_exp_series b (fun k => a_num k s) hsn,
      analyticOnNhd_exp_series b (fun k => a_den k s) hsd⟩
  · intro m
    obtain ⟨R, hR⟩ := exists_nat_gt (|b - m| / 2 + 1)
    have hbm_le : |(b - m) / 2| ≤ (R : ℝ) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hnum_enorm_ne_top : ∀ E : Set (hG.TraceSpace D),
        ∑' k : ℕ, ∫⁻ s in E, ‖(((b - m) / 2) ^ k / (k.factorial : ℝ)) * a_num k s‖ₑ ∂π_b ≠ ⊤ := by
      intro E
      have hle : ∑' k : ℕ, ∫⁻ s in E, ‖(((b - m) / 2) ^ k / (k.factorial : ℝ)) * a_num k s‖ₑ ∂π_b ≤
          ∑' k : ℕ, ENNReal.ofReal (∫ s, ((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_num k s| ∂π_b) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have hint_k : Integrable (fun s => ((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_num k s|) π_b :=
          (ha_num_int k).abs.const_mul _
        rw [ofReal_integral_eq_lintegral_ofReal hint_k (Eventually.of_forall fun _ => by positivity)]
        refine (lintegral_mono_set (subset_univ E)).trans (by
          rw [Measure.restrict_univ]
          refine lintegral_mono fun s => ?_
          rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_div, abs_pow,
            abs_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos k))]
          exact ENNReal.ofReal_le_ofReal (by gcongr))
      exact ne_top_of_le_ne_top
        ((summable_iff_tsum_ofReal_ne_top fun k => integral_nonneg fun _ => by positivity).mp
          (hterm_summ_num R)) hle
    have hden_enorm_ne_top : ∀ E : Set (hG.TraceSpace D),
        ∑' k : ℕ, ∫⁻ s in E, ‖(((b - m) / 2) ^ k / (k.factorial : ℝ)) * a_den k s‖ₑ ∂π_b ≠ ⊤ := by
      intro E
      have hle : ∑' k : ℕ, ∫⁻ s in E, ‖(((b - m) / 2) ^ k / (k.factorial : ℝ)) * a_den k s‖ₑ ∂π_b ≤
          ∑' k : ℕ, ENNReal.ofReal (∫ s, ((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_den k s| ∂π_b) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have hint_k : Integrable (fun s => ((R : ℝ) ^ k / (k.factorial : ℝ)) * |a_den k s|) π_b :=
          (ha_den_int k).abs.const_mul _
        rw [ofReal_integral_eq_lintegral_ofReal hint_k (Eventually.of_forall fun _ => by positivity)]
        refine (lintegral_mono_set (subset_univ E)).trans (by
          rw [Measure.restrict_univ]
          refine lintegral_mono fun s => ?_
          rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_div, abs_pow,
            abs_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos k))]
          exact ENNReal.ofReal_le_ofReal (by gcongr))
      exact ne_top_of_le_ne_top
        ((summable_iff_tsum_ofReal_ne_top fun k => integral_nonneg fun _ => by positivity).mp
          (hterm_summ_den R)) hle
    have hnumR_int : Integrable (fun s => numR s m) π_b :=
      integrable_tsum_of_lintegral (fun k => ((ha_num_int k).const_mul _).aestronglyMeasurable)
        (by simpa [Measure.restrict_univ] using hnum_enorm_ne_top univ)
    have hdenR_int : Integrable (fun s => denR s m) π_b :=
      integrable_tsum_of_lintegral (fun k => ((ha_den_int k).const_mul _).aestronglyMeasurable)
        (by simpa [Measure.restrict_univ] using hden_enorm_ne_top univ)
    have hnumR_set : ∀ E : Set (hG.TraceSpace D), MeasurableSet E →
        ∫ s in E, numR s m ∂π_b =
          ∫ p in π_J ⁻¹' E, F p.1 * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure := by
      intro E hE
      have h1 : ∫ s in E, numR s m ∂π_b =
          ∑' k : ℕ, ∫ s in E, (((b - m) / 2) ^ k / (k.factorial : ℝ)) * a_num k s ∂π_b :=
        integral_tsum (fun k => ((ha_num_int k).const_mul _).integrableOn.aestronglyMeasurable)
          (hnum_enorm_ne_top E)
      have h2 : ∫ p in π_J ⁻¹' E, F p.1 * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure =
          ∑' k : ℕ, ∫ p in π_J ⁻¹' E,
            (((b - m) / 2) ^ k / (k.factorial : ℝ)) * (F p.1 * p.2 ^ k) ∂J.toMeasure := by
        have hexp_eq : (fun p : TemperedField × ℝ => F p.1 * Real.exp ((b - m) * p.2 / 2)) =
            fun p => ∑' k : ℕ, (((b - m) / 2) ^ k / (k.factorial : ℝ)) * (F p.1 * p.2 ^ k) := by
          funext p
          rw [show (b - m) * p.2 / 2 = ((b - m) / 2) * p.2 by ring,
            real_exp_eq_tsum_div, ← tsum_mul_left]
          refine tsum_congr fun k => ?_; rw [mul_pow]; ring
        rw [hexp_eq]
        refine integral_tsum (fun k => (((hFpow_memLp k).integrable one_le_two).const_mul _).integrableOn.aestronglyMeasurable) ?_
        have hle : ∑' k : ℕ, ∫⁻ p in π_J ⁻¹' E,
            ‖(((b - m) / 2) ^ k / (k.factorial : ℝ)) * (F p.1 * p.2 ^ k)‖ₑ ∂J.toMeasure ≤
            ∫⁻ p : TemperedField × ℝ, ENNReal.ofReal (MF * Real.exp (((R : ℝ) + 1) * |p.2|)) ∂J.toMeasure := by
          rw [← lintegral_tsum fun k =>
            (((hFpow_memLp k).integrable one_le_two).const_mul _).aestronglyMeasurable.enorm.restrict]
          refine (lintegral_mono_set (subset_univ _)).trans ?_
          rw [Measure.restrict_univ]
          refine lintegral_mono fun p => ?_
          have hsum_le : ∑' k : ℕ, ‖(((b - m) / 2) ^ k / (k.factorial : ℝ)) * (F p.1 * p.2 ^ k)‖ₑ ≤
              ∑' k : ℕ, ENNReal.ofReal (MF * (((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ))) := by
            refine ENNReal.tsum_le_tsum fun k => ?_
            rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_div, abs_pow, abs_mul, abs_pow,
              abs_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos k)), mul_pow]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := hMF p.1
            have hfac : 0 ≤ (R : ℝ) ^ k / (k.factorial : ℝ) := by positivity
            calc |(b - m) / 2| ^ k / (k.factorial : ℝ) * (|F p.1| * |p.2| ^ k)
                ≤ (R : ℝ) ^ k / (k.factorial : ℝ) * (MF * |p.2| ^ k) := by gcongr
              _ = MF * ((R : ℝ) ^ k * |p.2| ^ k / (k.factorial : ℝ)) := by ring
          refine hsum_le.trans ?_
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            ((Real.summable_pow_div_factorial ((R : ℝ) * |p.2|)).mul_left MF)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_left, ← real_exp_eq_tsum_div]
          gcongr; nlinarith [abs_nonneg p.2]
        have hfin : ∫⁻ p : TemperedField × ℝ,
            ENNReal.ofReal (MF * Real.exp (((R : ℝ) + 1) * |p.2|)) ∂J.toMeasure ≠ ⊤ := by
          have hint_e := (hJ_exp ((R : ℝ) + 1) (by positivity)).const_mul MF
          rw [← ofReal_integral_eq_lintegral_ofReal hint_e (Eventually.of_forall fun _ => by positivity)]
          exact ENNReal.ofReal_ne_top
        exact ne_top_of_le_ne_top hfin hle
      rw [h1, h2]
      refine tsum_congr fun k => ?_
      rw [integral_const_mul, integral_const_mul, ha_num_set k E hE]
    have hdenR_set : ∀ E : Set (hG.TraceSpace D), MeasurableSet E →
        ∫ s in E, denR s m ∂π_b =
          ∫ p in π_J ⁻¹' E, Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure := by
      intro E hE
      have h1 : ∫ s in E, denR s m ∂π_b =
          ∑' k : ℕ, ∫ s in E, (((b - m) / 2) ^ k / (k.factorial : ℝ)) * a_den k s ∂π_b :=
        integral_tsum (fun k => ((ha_den_int k).const_mul _).integrableOn.aestronglyMeasurable)
          (hden_enorm_ne_top E)
      have h2 : ∫ p in π_J ⁻¹' E, Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure =
          ∑' k : ℕ, ∫ p in π_J ⁻¹' E,
            (((b - m) / 2) ^ k / (k.factorial : ℝ)) * p.2 ^ k ∂J.toMeasure := by
        have hexp_eq : (fun p : TemperedField × ℝ => Real.exp ((b - m) * p.2 / 2)) =
            fun p => ∑' k : ℕ, (((b - m) / 2) ^ k / (k.factorial : ℝ)) * p.2 ^ k := by
          funext p
          rw [show (b - m) * p.2 / 2 = ((b - m) / 2) * p.2 by ring, real_exp_eq_tsum_div]
          refine tsum_congr fun k => ?_; rw [mul_pow]; ring
        rw [hexp_eq]
        refine integral_tsum (fun k => (((hpow_memLp k).integrable one_le_two).const_mul _).integrableOn.aestronglyMeasurable) ?_
        have hle : ∑' k : ℕ, ∫⁻ p in π_J ⁻¹' E,
            ‖(((b - m) / 2) ^ k / (k.factorial : ℝ)) * p.2 ^ k‖ₑ ∂J.toMeasure ≤
            ∫⁻ p : TemperedField × ℝ, ENNReal.ofReal (Real.exp (((R : ℝ) + 1) * |p.2|)) ∂J.toMeasure := by
          rw [← lintegral_tsum fun k =>
            (((hpow_memLp k).integrable one_le_two).const_mul _).aestronglyMeasurable.enorm.restrict]
          refine (lintegral_mono_set (subset_univ _)).trans ?_
          rw [Measure.restrict_univ]
          refine lintegral_mono fun p => ?_
          have hsum_le : ∑' k : ℕ, ‖(((b - m) / 2) ^ k / (k.factorial : ℝ)) * p.2 ^ k‖ₑ ≤
              ∑' k : ℕ, ENNReal.ofReal ((((R : ℝ) * |p.2|) ^ k / (k.factorial : ℝ))) := by
            refine ENNReal.tsum_le_tsum fun k => ?_
            rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_div, abs_pow, abs_pow,
              abs_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos k)), mul_pow]
            refine ENNReal.ofReal_le_ofReal ?_
            calc |(b - m) / 2| ^ k / (k.factorial : ℝ) * |p.2| ^ k
                ≤ (R : ℝ) ^ k / (k.factorial : ℝ) * |p.2| ^ k := by gcongr
              _ = (R : ℝ) ^ k * |p.2| ^ k / (k.factorial : ℝ) := by ring
          refine hsum_le.trans ?_
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            (Real.summable_pow_div_factorial ((R : ℝ) * |p.2|))]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← real_exp_eq_tsum_div]
          exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg p.2])
        have hfin : ∫⁻ p : TemperedField × ℝ,
            ENNReal.ofReal (Real.exp (((R : ℝ) + 1) * |p.2|)) ∂J.toMeasure ≠ ⊤ := by
          have hint_e := hJ_exp ((R : ℝ) + 1) (by positivity)
          rw [← ofReal_integral_eq_lintegral_ofReal hint_e (Eventually.of_forall fun _ => by positivity)]
          exact ENNReal.ofReal_ne_top
        exact ne_top_of_le_ne_top hfin hle
      rw [h1, h2]
      refine tsum_congr fun k => ?_
      rw [integral_const_mul, integral_const_mul, ha_den_set k E hE]
    have hexp_int : Integrable (fun p : TemperedField × ℝ => Real.exp ((b - m) * p.2 / 2)) J.toMeasure := by
      refine (hJ_exp (|b - m| / 2 + 1) (by positivity)).mono'
        (Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have h1 : (b - m) * p.2 / 2 ≤ |(b - m) * p.2 / 2| := le_abs_self _
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      nlinarith [abs_nonneg p.2]
    have hZ_pos : 0 < ∫ p : TemperedField × ℝ, Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure := by
      refine (integral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun _ => (Real.exp_pos _).le) hexp_int).mpr ?_
      have : Function.support (fun p : TemperedField × ℝ => Real.exp ((b - m) * p.2 / 2)) = univ := by
        ext p; simp [(Real.exp_pos _).ne']
      rw [this, measure_univ]; exact one_pos
    constructor
    · have hdenR_meas : Measurable (fun s => denR s m) :=
        Measurable.tsum fun k => measurable_const.mul (ha_den_sm k).measurable
      let E₀ : Set (hG.TraceSpace D) := {s | denR s m ≤ 0}
      have hE₀ : MeasurableSet E₀ := hdenR_meas measurableSet_Iic
      have hle0 : ∫ s in E₀, denR s m ∂π_b ≤ 0 :=
        setIntegral_nonpos hE₀ fun s hs => hs
      have hge0 : 0 ≤ ∫ p in π_J ⁻¹' E₀, Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure :=
        setIntegral_nonneg (hπJ_meas hE₀) fun p _ => (Real.exp_pos _).le
      have heq0 : ∫ p in π_J ⁻¹' E₀, Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure = 0 :=
        le_antisymm (hdenR_set E₀ hE₀ ▸ hle0) hge0
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ => (Real.exp_pos _).le) hexp_int.integrableOn).mp heq0
      have hnullJ : J.toMeasure (π_J ⁻¹' E₀) = 0 := by
        have hfalse : ∀ᵐ p ∂(J.toMeasure.restrict (π_J ⁻¹' E₀)), False :=
          hae0.mono fun p hp => (Real.exp_pos _).ne' hp
        rw [ae_iff] at hfalse
        simpa [Measure.restrict_apply_univ] using hfalse
      have hnullπ : π_b E₀ = 0 := by
        rw [← hJ_map, Measure.map_apply hπJ_meas hE₀, hnullJ]
      have hae_pos : ∀ᵐ s ∂π_b, 0 < denR s m := by
        rw [ae_iff]
        have hset_eq : {s : hG.TraceSpace D | ¬ (0 < denR s m)} = E₀ := by
          ext s; simp [E₀]
        rw [hset_eq]
        exact hnullπ
      filter_upwards [hae_pos] with s hs
      rw [hdenC_real s m, Complex.ofReal_re]
      exact hs
    · obtain ⟨MK, hMK⟩ := hG.condKernel_bounded D m F hF
      have hK_meas : Measurable (fun s => hG.condKernel D m s F) :=
        hG.condKernel_measurable D m F hF
      have hint_lhs : Integrable (fun s => hG.condKernel D m s F * denR s m) π_b :=
        hdenR_int.bdd_mul hK_meas.aestronglyMeasurable (Eventually.of_forall fun s => by
          simpa [Real.norm_eq_abs] using hMK s)
      have hae_real : (fun s => hG.condKernel D m s F * denR s m) =ᵐ[π_b] (fun s => numR s m) := by
        refine hint_lhs.ae_eq_of_forall_setIntegral_eq _ _ hnumR_int fun E hE _ => ?_
        have hpull := setIntegral_mul_eq_of_forall_setIntegral_eq hπJ_meas
          (hJ_map.symm ▸ hdenR_int) hexp_int
          (fun A hA => by simpa only [hJ_map] using hdenR_set A hA)
          hK_meas hMK hE
        simp only [hJ_map] at hpull
        rw [hpull, hnumR_set E hE]
        let G₁ : TemperedField → ℝ := fun ξ =>
          E.indicator (fun s => hG.condKernel D m s F) (hG.traceMap D ξ)
        let G₂ : TemperedField → ℝ := fun ξ =>
          E.indicator (fun _ => (1 : ℝ)) (hG.traceMap D ξ) * F ξ
        have hG₁_meas : Measurable G₁ := (hK_meas.indicator hE).comp (hG.traceMap_measurable D)
        have hG₁_bdd : ∃ M, ∀ ξ, |G₁ ξ| ≤ M := ⟨max MK 0, fun ξ => by
          dsimp [G₁]; by_cases h : hG.traceMap D ξ ∈ E
          · simp [h, (hMK _).trans (le_max_left _ _)]
          · simp [h]⟩
        have hG₂_meas : Measurable G₂ :=
          ((measurable_const.indicator hE).comp (hG.traceMap_measurable D)).mul hF_meas
        have hG₂_bdd : ∃ M, ∀ ξ, |G₂ ξ| ≤ M := ⟨MF, fun ξ => by
          dsimp [G₂]; by_cases h : hG.traceMap D ξ ∈ E
          · simp [h, hMF ξ]
          · simp [h, hMF_nn]⟩
        have ht₁ := hJ_tilt m G₁ hG₁_meas hG₁_bdd
        have ht₂ := hJ_tilt m G₂ hG₂_meas hG₂_bdd
        have hG₁_lhs : ∫ ξ, G₁ ξ ∂(S.torusLaw L m).toMeasure =
            ∫ ξ in hG.traceMap D ⁻¹' E, hG.condKernel D m (hG.traceMap D ξ) F
              ∂(S.torusLaw L m).toMeasure := by
          have : G₁ = (hG.traceMap D ⁻¹' E).indicator (fun ξ => hG.condKernel D m (hG.traceMap D ξ) F) := by
            funext ξ; dsimp [G₁]; by_cases h : hG.traceMap D ξ ∈ E <;> simp [h]
          rw [this, integral_indicator (hG.traceMap_measurable D hE)]
        have hG₂_lhs : ∫ ξ, G₂ ξ ∂(S.torusLaw L m).toMeasure =
            ∫ ξ in hG.traceMap D ⁻¹' E, F ξ ∂(S.torusLaw L m).toMeasure := by
          have : G₂ = (hG.traceMap D ⁻¹' E).indicator F := by
            funext ξ; dsimp [G₂]; by_cases h : hG.traceMap D ξ ∈ E <;> simp [h]
          rw [this, integral_indicator (hG.traceMap_measurable D hE)]
        have hG₁_rhs : ∫ p : TemperedField × ℝ, G₁ p.1 * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure =
            ∫ p in π_J ⁻¹' E, hG.condKernel D m (π_J p) F * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure := by
          have : (fun p : TemperedField × ℝ => G₁ p.1 * Real.exp ((b - m) * p.2 / 2)) =
              (π_J ⁻¹' E).indicator (fun p => hG.condKernel D m (π_J p) F * Real.exp ((b - m) * p.2 / 2)) := by
            funext p; dsimp [G₁, π_J]; by_cases h : hG.traceMap D p.1 ∈ E <;> simp [h]
          rw [this, integral_indicator (hπJ_meas hE)]
        have hG₂_rhs : ∫ p : TemperedField × ℝ, G₂ p.1 * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure =
            ∫ p in π_J ⁻¹' E, F p.1 * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure := by
          have : (fun p : TemperedField × ℝ => G₂ p.1 * Real.exp ((b - m) * p.2 / 2)) =
              (π_J ⁻¹' E).indicator (fun p => F p.1 * Real.exp ((b - m) * p.2 / 2)) := by
            funext p; dsimp [G₂, π_J]; by_cases h : hG.traceMap D p.1 ∈ E <;> simp [h]
          rw [this, integral_indicator (hπJ_meas hE)]
        have hcond := hG.torus_cond_eq D T' m F hF (hG.traceMap D ⁻¹' E)
          (hG.exteriorEvent_of_trace D E hE)
        have hdiv_eq :
            (∫ p in π_J ⁻¹' E, hG.condKernel D m (π_J p) F * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure) /
              (∫ p : TemperedField × ℝ, Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure) =
            (∫ p in π_J ⁻¹' E, F p.1 * Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure) /
              (∫ p : TemperedField × ℝ, Real.exp ((b - m) * p.2 / 2) ∂J.toMeasure) := by
          rw [← hG₁_rhs, ← ht₁, hG₁_lhs, ← hcond, ← hG₂_lhs, ht₂, hG₂_rhs]
        exact (div_left_inj' hZ_pos.ne').mp hdiv_eq
      filter_upwards [hae_real] with s hs
      rw [hdenC_real s m, hnumC_real s m]
      exact_mod_cast hs

/-- Helper: transport `Measurable` across `Eq.rec` on `Domain`. -/
private lemma measurable_eqRec_trace
    {S : Phi4Setup} (hG : Goel287Inputs S)
    {D₁ D₂ : hG.Domain} (hD : D₁ = D₂) :
    @Measurable (hG.TraceSpace D₁) (hG.TraceSpace D₂) (hG.traceMeas D₁) (hG.traceMeas D₂)
      (fun s => Eq.rec (motive := fun D _ => hG.TraceSpace D) s hD) := by
  subst hD
  exact measurable_id

/-- Product of two `FieldPoly`s as a single `FieldPoly`. -/
private def fieldPolyMul (P Q : FieldPoly) : FieldPoly where
  terms := P.terms * Q.terms
  coeff := fun idx =>
    let ij := finProdFinEquiv.symm idx
    P.coeff ij.1 * Q.coeff ij.2
  deg := fun idx =>
    let ij := finProdFinEquiv.symm idx
    P.deg ij.1 + Q.deg ij.2
  tests := fun idx m =>
    let ij := finProdFinEquiv.symm idx
    if hm : m.val < P.deg ij.1 then
      P.tests ij.1 ⟨m.val, hm⟩
    else
      Q.tests ij.2 ⟨m.val - P.deg ij.1, by
        have hlt : m.val < P.deg ij.1 + Q.deg ij.2 := m.isLt
        omega⟩

private lemma fieldPolyMul_eval (P Q : FieldPoly) (ξ : TemperedField) :
    (fieldPolyMul P Q).eval ξ = P.eval ξ * Q.eval ξ := by
  unfold FieldPoly.eval fieldPolyMul
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun idx => ?_
  set ij := finProdFinEquiv.symm idx
  have hprod : ∏ m : Fin (P.deg ij.1 + Q.deg ij.2),
      ξ (if hm : m.val < P.deg ij.1 then P.tests ij.1 ⟨m.val, hm⟩
         else Q.tests ij.2 ⟨m.val - P.deg ij.1, by have hlt := m.isLt; omega⟩) =
      (∏ m : Fin (P.deg ij.1), ξ (P.tests ij.1 m)) * (∏ m : Fin (Q.deg ij.2), ξ (Q.tests ij.2 m)) := by
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun m _ => ?_
      simp [Fin.castAdd, m.isLt]
    · refine Finset.prod_congr rfl fun m _ => ?_
      have hnot : ¬ (P.deg ij.1 + m.val < P.deg ij.1) := by omega
      simp [Fin.natAdd, hnot]
  rw [hprod]; ring

private lemma fieldPolyMul_evalLat (n halfL : ℕ) (P Q : FieldPoly) (φ : LatSite n halfL → ℝ) :
    (∑ k : Fin (fieldPolyMul P Q).terms, (fieldPolyMul P Q).coeff k *
        ∏ j : Fin ((fieldPolyMul P Q).deg k), latticeSmear n halfL ((fieldPolyMul P Q).tests k j) φ) =
      (∑ k : Fin P.terms, P.coeff k * ∏ j : Fin (P.deg k), latticeSmear n halfL (P.tests k j) φ) *
      (∑ k : Fin Q.terms, Q.coeff k * ∏ j : Fin (Q.deg k), latticeSmear n halfL (Q.tests k j) φ) := by
  unfold fieldPolyMul
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun idx => ?_
  set ij := finProdFinEquiv.symm idx
  have hprod : ∏ m : Fin (P.deg ij.1 + Q.deg ij.2),
      latticeSmear n halfL
        (if hm : m.val < P.deg ij.1 then P.tests ij.1 ⟨m.val, hm⟩
         else Q.tests ij.2 ⟨m.val - P.deg ij.1, by have hlt := m.isLt; omega⟩) φ =
      (∏ m : Fin (P.deg ij.1), latticeSmear n halfL (P.tests ij.1 m) φ) *
      (∏ m : Fin (Q.deg ij.2), latticeSmear n halfL (Q.tests ij.2 m) φ) := by
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun m _ => ?_
      simp [Fin.castAdd, m.isLt]
    · refine Finset.prod_congr rfl fun m _ => ?_
      have hnot : ¬ (P.deg ij.1 + m.val < P.deg ij.1) := by omega
      simp [Fin.natAdd, hnot]
  rw [hprod]; ring

private lemma fieldPolyMul_compact (P Q : FieldPoly)
    (hP : ∀ k j, HasCompactSupport (P.tests k j : E3 → ℝ))
    (hQ : ∀ k j, HasCompactSupport (Q.tests k j : E3 → ℝ)) :
    ∀ k j, HasCompactSupport ((fieldPolyMul P Q).tests k j : E3 → ℝ) := by
  intro k j
  dsimp [fieldPolyMul]
  split_ifs
  · exact hP _ _
  · exact hQ _ _

private lemma motionTest_hasCompactSupport (T : EuclideanMotion) {f : RealTest}
    (hf : HasCompactSupport (f : E3 → ℝ)) :
    HasCompactSupport (motionTest T f : E3 → ℝ) := by
  have hcont : Continuous T.apply := T.rot.continuous.add continuous_const
  have hEq : (motionTest T f : E3 → ℝ) = fun x => f (T.symm.apply x) :=
    funext fun x => motionTest_apply T f x
  rw [hEq]
  refine HasCompactSupport.of_support_subset_isCompact (hf.isCompact.image hcont) ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  exact ⟨T.symm.apply x, subset_tsupport _ hx, euclideanMotion_symm_apply T x⟩

private lemma motionTest_tsupport_subset (T : EuclideanMotion) {f : RealTest} {U : Set E3}
    (hf : tsupport (f : E3 → ℝ) ⊆ U) :
    tsupport (motionTest T f : E3 → ℝ) ⊆ T.apply '' U := by
  have hEq : (motionTest T f : E3 → ℝ) = f ∘ T.symm.apply :=
    funext fun x => motionTest_apply T f x
  rw [hEq]
  have hcont_symm : Continuous T.symm.apply := T.rot.symm.continuous.add continuous_const
  have hsub : tsupport (f ∘ T.symm.apply) ⊆ T.symm.apply ⁻¹' tsupport (f : E3 → ℝ) :=
    tsupport_comp_subset_preimage (f : E3 → ℝ) hcont_symm
  intro x hx
  exact ⟨T.symm.apply x, hf (hsub hx), euclideanMotion_symm_apply T x⟩

/-- **Lemma 4.1** (`\label{covariance}`): Euclidean invariance and reflection positivity across
every plane for `S.criticalLaw` and every accumulation law of `X_R / √A(R)` as `R → ∞`. -/
theorem lemma_2_proved
    (S : Phi4Setup)
    (hZ : ZhaoInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs) :
    Lemma2Conclusion S := by
  -- Part 1: Euclidean invariance of S.criticalLaw
  have hEucl_crit : IsEuclideanInvariant S.criticalLaw := by
    let b : ℝ := hPW.m_PW + 1
    have hb_PW : hPW.m_PW < b := by dsimp [b]; linarith
    have hb_high : hG.b_high ≤ b := le_trans hPW.hm_PW hb_PW.le
    have hinf_eucl : ∀ m : ℝ, hPW.m_PW < m → IsEuclideanInvariant (hPW.infVolLaw m) := by
      intro m hm
      rw [← hPW.pw_eq_infVol m hm]
      exact hPW.pw_euclidean_invariant m hm
    -- Cross-mass equivalence on every dyadic torus k ≥ k_min, proved via torus_joint_limit_and_tilt
    have htorus_equiv_mass : ∀ (k : ℕ), hG.k_min ≤ k → ∀ (m₁ m₂ : ℝ),
        ∀ E : Set TemperedField, MeasurableSet E →
          ((S.torusLaw k m₁).toMeasure E = 0 ↔ (S.torusLaw k m₂).toMeasure E = 0) := by
      intro k hk m₁ m₂ E hE
      obtain ⟨J, hJ_fst, hJ_exp, hJ_tilt⟩ := torus_joint_limit_and_tilt S hG hStd b hb_high k hk
      have h1 := torusLaw_ae_iff_of_tilt (μ_m := (S.torusLaw k m₁).toMeasure) hJ_fst hJ_exp (hJ_tilt m₁) hE
      have h2 := torusLaw_ae_iff_of_tilt (μ_m := (S.torusLaw k m₂).toMeasure) hJ_fst hJ_exp (hJ_tilt m₂) hE
      exact h1.trans h2.symm
    -- Collar-smear convergence under infVolLaw m (m > m_PW) from [G, Lemma 3.3] + tilt + [G, (5.1)]
    have hcollar_infVol : ∀ (m : ℝ), hPW.m_PW < m → ∀ (D : hG.Domain),
        ∀ᵐ ω ∂(hPW.infVolLaw m).toMeasure,
          Tendsto (fun n => hG.collarApprox D n ω) atTop (@nhds _ (hG.traceTop D) (hG.traceMap D ω)) := by
      intro m hm D
      let U := hG.domChart D
      let kU := hG.chartEnclosing U
      let N : Set TemperedField :=
        {ω | ¬ Tendsto (fun n => hG.collarApprox D n ω) atTop (@nhds _ (hG.traceTop D) (hG.traceMap D ω))}
      have hN_chart : hG.IsChartEvent U N := hG.collarConvEvent_isChart D
      have hN_meas : MeasurableSet N := hG.chartEvent_measurable U N hN_chart
      have h0_bhigh : (S.torusLaw kU hG.b_high).toMeasure N = 0 :=
        ae_iff.mp (hG.collarApprox_tendsto_ae D kU le_rfl)
      have h0_m : (S.torusLaw kU m).toMeasure N = 0 :=
        (htorus_equiv_mass kU (hG.hchartEnclosing U) hG.b_high m N hN_meas).mp h0_bhigh
      have h0_inf : (hPW.infVolLaw m).toMeasure N = 0 :=
        (hPW.infVolLaw_chart_equiv_torus m hm U kU le_rfl N hN_chart).mpr h0_m
      exact ae_iff.mpr h0_inf
    -- Proved A4: trace transport compatibility a.e. under infVolLaw m (m > m_PW)
    have hinfVol_traceTransport : ∀ (m : ℝ), hPW.m_PW < m → ∀ (D : hG.Domain) (T : EuclideanMotion),
        ∀ᵐ ω ∂(hPW.infVolLaw m).toMeasure,
          hG.traceMap (hG.domTransport T D) (motionFieldMap T ω) =
            hG.traceTransport D T (hG.traceMap D ω) := by
      intro m hm D T
      have hmp : MeasurePreserving (motionFieldMap T) (hPW.infVolLaw m).toMeasure
          (hPW.infVolLaw m).toMeasure :=
        ⟨(motionFieldMap T).continuous.measurable, congr_arg Subtype.val (hinf_eucl m hm T)⟩
      have h1 := hcollar_infVol m hm D
      have h2 := hmp.quasiMeasurePreserving.ae (hcollar_infVol m hm (hG.domTransport T D))
      filter_upwards [h1, h2] with ω hω₁ hω₂
      letI : TopologicalSpace (hG.TraceSpace D) := hG.traceTop D
      letI : TopologicalSpace (hG.TraceSpace (hG.domTransport T D)) := hG.traceTop (hG.domTransport T D)
      letI : T2Space (hG.TraceSpace (hG.domTransport T D)) := hG.traceT2 (hG.domTransport T D)
      have h3 : Tendsto (fun n => hG.traceTransport D T (hG.collarApprox D n ω)) atTop
          (𝓝 (hG.traceTransport D T (hG.traceMap D ω))) :=
        ((hG.traceTransport_continuous D T).continuousAt.tendsto).comp hω₁
      have hEq : (fun n => hG.collarApprox (hG.domTransport T D) n (motionFieldMap T ω)) =
          fun n => hG.traceTransport D T (hG.collarApprox D n ω) :=
        funext fun n => hG.collarApprox_transport D T n ω
      rw [hEq] at hω₂
      exact tendsto_nhds_unique hω₂ h3
    -- Proved A3: trace transport compatibility a.e. under S.criticalLaw
    have hcrit_traceTransport : ∀ (D : hG.Domain) (T : EuclideanMotion),
        ∀ᵐ ω ∂S.criticalLaw.toMeasure,
          hG.traceMap (hG.domTransport T D) (motionFieldMap T ω) =
            hG.traceTransport D T (hG.traceMap D ω) := by
      intro D T
      let U₁ := hG.domChart D
      let N₁ : Set TemperedField :=
        {ω | ¬ Tendsto (fun n => hG.collarApprox D n ω) atTop (@nhds _ (hG.traceTop D) (hG.traceMap D ω))}
      have hN₁_chart : hG.IsChartEvent U₁ N₁ := hG.collarConvEvent_isChart D
      have hN₁_meas : MeasurableSet N₁ := hG.chartEvent_measurable U₁ N₁ hN₁_chart
      have hN₁_crit : S.criticalLaw.toMeasure N₁ = 0 := by
        refine hG.critical_locallyNormal U₁ N₁ hN₁_chart ?_
        exact (htorus_equiv_mass (hG.chartEnclosing U₁) (hG.hchartEnclosing U₁) hG.b_high S.mu_c N₁ hN₁_meas).mp
          (ae_iff.mp (hG.collarApprox_tendsto_ae D (hG.chartEnclosing U₁) le_rfl))
      let D' := hG.domTransport T D
      let U₂ := hG.chartTransport T.symm (hG.domChart D')
      let N_D' : Set TemperedField :=
        {ξ | ¬ Tendsto (fun n => hG.collarApprox D' n ξ) atTop (@nhds _ (hG.traceTop D') (hG.traceMap D' ξ))}
      let N₂ : Set TemperedField := motionFieldMap T ⁻¹' N_D'
      have hN₂_chart : hG.IsChartEvent U₂ N₂ := by
        simpa [U₂, N₂, euclideanMotion_symm_symm] using
          hG.chartEvent_transport (hG.domChart D') T.symm N_D' (hG.collarConvEvent_isChart D')
      have hN₂_meas : MeasurableSet N₂ := hG.chartEvent_measurable U₂ N₂ hN₂_chart
      have hN₂_inf : (hPW.infVolLaw b).toMeasure N₂ = 0 := by
        have hmp : MeasurePreserving (motionFieldMap T) (hPW.infVolLaw b).toMeasure
            (hPW.infVolLaw b).toMeasure :=
          ⟨(motionFieldMap T).continuous.measurable, congr_arg Subtype.val (hinf_eucl b hb_PW T)⟩
        have h0 : (hPW.infVolLaw b).toMeasure N_D' = 0 := ae_iff.mp (hcollar_infVol b hb_PW D')
        have hN_D'_meas : MeasurableSet N_D' :=
          hG.chartEvent_measurable (hG.domChart D') N_D' (hG.collarConvEvent_isChart D')
        rw [← hmp.map_eq, Measure.map_apply hmp.measurable hN_D'_meas] at h0
        exact h0
      have hN₂_crit : S.criticalLaw.toMeasure N₂ = 0 := by
        refine hG.critical_locallyNormal U₂ N₂ hN₂_chart ?_
        have h0_b := (hPW.infVolLaw_chart_equiv_torus b hb_PW U₂ (hG.chartEnclosing U₂) le_rfl N₂ hN₂_chart).mp hN₂_inf
        exact (htorus_equiv_mass (hG.chartEnclosing U₂) (hG.hchartEnclosing U₂) b S.mu_c N₂ hN₂_meas).mp h0_b
      filter_upwards [ae_iff.mpr hN₁_crit, ae_iff.mpr hN₂_crit] with ω hω₁ hω₂
      letI : TopologicalSpace (hG.TraceSpace D) := hG.traceTop D
      letI : TopologicalSpace (hG.TraceSpace D') := hG.traceTop D'
      letI : T2Space (hG.TraceSpace D') := hG.traceT2 D'
      have h3 : Tendsto (fun n => hG.traceTransport D T (hG.collarApprox D n ω)) atTop
          (𝓝 (hG.traceTransport D T (hG.traceMap D ω))) :=
        ((hG.traceTransport_continuous D T).continuousAt.tendsto).comp hω₁
      have hEq : (fun n => hG.collarApprox D' n (motionFieldMap T ω)) =
          fun n => hG.traceTransport D T (hG.collarApprox D n ω) :=
        funext fun n => hG.collarApprox_transport D T n ω
      change Tendsto (fun n => hG.collarApprox D' n (motionFieldMap T ω)) atTop
        (𝓝 (hG.traceMap D' (motionFieldMap T ω))) at hω₂
      rw [hEq] at hω₂
      exact tendsto_nhds_unique hω₂ h3
    -- Transport of a.e. trace properties on TraceSpace (TD) to TraceSpace D under torusLaw b
    have htorus_trace_transport : ∀ (T : EuclideanMotion) (D : hG.Domain)
        (P : hG.TraceSpace (hG.domTransport T D) → Prop),
        letI : MeasurableSpace (hG.TraceSpace (hG.domTransport T D)) :=
          hG.traceMeas (hG.domTransport T D)
        (∀ᵐ s' ∂((S.torusLaw (hG.domEnclosing D T) b).toMeasure.map
          (hG.traceMap (hG.domTransport T D))), P s') →
        ∀ᵐ ξ ∂(S.torusLaw (hG.domEnclosing D T) b).toMeasure,
          P (hG.traceTransport D T (hG.traceMap D ξ)) := by
      intro T D P hP
      let D' := hG.domTransport T D
      let L := hG.domEnclosing D T
      letI : MeasurableSpace (hG.TraceSpace D) := hG.traceMeas D
      letI : MeasurableSpace (hG.TraceSpace D') := hG.traceMeas D'
      obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
      rw [Measure.map_apply (hG.traceMap_measurable D') hN_meas] at hN_zero
      have hL_ge_D' : hG.chartEnclosing (hG.domChart D') ≤ L := by
        simpa [L, D', hG.domEnclosing_symm D T] using hG.hdomChart_le D' T.symm
      have hN_inf : (hPW.infVolLaw b).toMeasure (hG.traceMap D' ⁻¹' N) = 0 :=
        (hPW.infVolLaw_chart_equiv_torus b hb_PW (hG.domChart D') L hL_ge_D'
          (hG.traceMap D' ⁻¹' N) (hG.domChart_traceEvent D' N hN_meas)).mpr hN_zero
      have hmp : MeasurePreserving (motionFieldMap T) (hPW.infVolLaw b).toMeasure
          (hPW.infVolLaw b).toMeasure :=
        ⟨(motionFieldMap T).continuous.measurable, congr_arg Subtype.val (hinf_eucl b hb_PW T)⟩
      have hN_inf_ae : ∀ᵐ ξ ∂(hPW.infVolLaw b).toMeasure, hG.traceMap D' ξ ∉ N :=
        ae_iff.mpr (by simpa [Set.preimage] using hN_inf)
      have h1_inf : ∀ᵐ ξ ∂(hPW.infVolLaw b).toMeasure,
          hG.traceMap D' (motionFieldMap T ξ) ∉ N :=
        hmp.quasiMeasurePreserving.ae hN_inf_ae
      have h2_inf_ae : ∀ᵐ ξ ∂(hPW.infVolLaw b).toMeasure,
          hG.traceTransport D T (hG.traceMap D ξ) ∉ N := by
        filter_upwards [h1_inf, hinfVol_traceTransport b hb_PW D T] with ξ hξ hcomp
        rwa [hcomp] at hξ
      have h2_inf : (hPW.infVolLaw b).toMeasure (hG.traceMap D ⁻¹' (hG.traceTransport D T ⁻¹' N)) = 0 := by
        simpa [Set.preimage] using ae_iff.mp h2_inf_ae
      have h2_torus : (S.torusLaw L b).toMeasure (hG.traceMap D ⁻¹' (hG.traceTransport D T ⁻¹' N)) = 0 :=
        (hPW.infVolLaw_chart_equiv_torus b hb_PW (hG.domChart D) L (hG.hdomChart_le D T)
          (hG.traceMap D ⁻¹' (hG.traceTransport D T ⁻¹' N))
          (hG.domChart_traceEvent D (hG.traceTransport D T ⁻¹' N)
            (hG.traceTransport_measurable D T hN_meas))).mp h2_inf
      have h2_torus_ae : ∀ᵐ ξ ∂(S.torusLaw L b).toMeasure,
          hG.traceTransport D T (hG.traceMap D ξ) ∉ N :=
        ae_iff.mpr (by simpa [Set.preimage] using h2_torus)
      filter_upwards [h2_torus_ae] with ξ hξ
      by_contra hnotP
      exact hξ (hN_sub hnotP)
    have hker_cov_inf : ∀ (T : EuclideanMotion) (D : hG.Domain) (m : ℝ), hPW.m_PW < m →
        ∀ (F : TemperedField → ℝ), hG.IsInteriorTest D F →
        ∀ᵐ ξ ∂(hPW.infVolLaw m).toMeasure,
          hG.condKernel D m (hG.traceMap D ξ) F =
          hG.condKernel (hG.domTransport T D) m (hG.traceTransport D T (hG.traceMap D ξ))
            (fun ω => F (motionFieldMap T.symm ω)) := by
      intro T D m hm F hF
      letI : MeasurableSpace (hG.TraceSpace D) := hG.traceMeas D
      let μ := (hPW.infVolLaw m).toMeasure
      let π := μ.map (hG.traceMap D)
      haveI : IsProbabilityMeasure π :=
        ⟨by rw [Measure.map_apply (hG.traceMap_measurable D) MeasurableSet.univ, preimage_univ,
          measure_univ]⟩
      let F' : TemperedField → ℝ := fun ω => F (motionFieldMap T.symm ω)
      have hF' : hG.IsInteriorTest (hG.domTransport T D) F' := hG.interiorTest_transport D T F hF
      let f₁ : hG.TraceSpace D → ℝ := fun s => hG.condKernel D m s F
      let f₂ : hG.TraceSpace D → ℝ := fun s =>
        hG.condKernel (hG.domTransport T D) m (hG.traceTransport D T s) F'
      have hf₁_meas : Measurable f₁ := hG.condKernel_measurable D m F hF
      have hf₂_meas : Measurable f₂ :=
        (hG.condKernel_measurable (hG.domTransport T D) m F' hF').comp
          (hG.traceTransport_measurable D T)
      obtain ⟨M₁, hM₁⟩ := hG.condKernel_bounded D m F hF
      obtain ⟨M₂, hM₂⟩ := hG.condKernel_bounded (hG.domTransport T D) m F' hF'
      have hf₁_int : Integrable f₁ π :=
        Integrable.of_bound hf₁_meas.aestronglyMeasurable M₁ (Eventually.of_forall fun s => by
          simpa [Real.norm_eq_abs] using hM₁ s)
      have hf₂_int : Integrable f₂ π :=
        Integrable.of_bound hf₂_meas.aestronglyMeasurable M₂ (Eventually.of_forall fun s => by
          simpa [Real.norm_eq_abs] using hM₂ (hG.traceTransport D T s))
      have hae_π : f₁ =ᵐ[π] f₂ := by
        refine hf₁_int.ae_eq_of_forall_setIntegral_eq _ _ hf₂_int fun E hE _ => ?_
        rw [setIntegral_map hE hf₁_meas.aestronglyMeasurable (hG.traceMap_measurable D).aemeasurable,
          setIntegral_map hE hf₂_meas.aestronglyMeasurable (hG.traceMap_measurable D).aemeasurable]
        dsimp [f₁, f₂]
        rw [← hPW.infVolLaw_cond_eq m hm D F hF (hG.traceMap D ⁻¹' E) (hG.exteriorEvent_of_trace D E hE)]
        let invTr : hG.TraceSpace (hG.domTransport T D) → hG.TraceSpace D := fun s' =>
          Eq.rec (motive := fun D' _ => hG.TraceSpace D')
            (hG.traceTransport (hG.domTransport T D) T.symm s') (hG.domTransport_symm D T)
        have hinvTr_meas : @Measurable (hG.TraceSpace (hG.domTransport T D)) (hG.TraceSpace D)
            (hG.traceMeas (hG.domTransport T D)) (hG.traceMeas D) invTr :=
          (measurable_eqRec_trace hG (hG.domTransport_symm D T)).comp
            (hG.traceTransport_measurable (hG.domTransport T D) T.symm)
        let E' : Set (hG.TraceSpace (hG.domTransport T D)) := invTr ⁻¹' E
        have hE' : @MeasurableSet (hG.TraceSpace (hG.domTransport T D))
            (hG.traceMeas (hG.domTransport T D)) E' := hinvTr_meas hE
        have hT_meas : Measurable (motionFieldMap T) := (motionFieldMap T).continuous.measurable
        have hμ_map : μ.map (motionFieldMap T) = μ := congr_arg Subtype.val (hinf_eucl m hm T)
        have hset_ae : (hG.traceMap D ⁻¹' E : Set TemperedField) =ᵐ[μ]
            ((motionFieldMap T) ⁻¹' (hG.traceMap (hG.domTransport T D) ⁻¹' E')) := by
          filter_upwards [hinfVol_traceTransport m hm D T] with ξ hξ
          simp only [Set.mem_preimage, E', invTr, hξ, hG.traceTransport_symm D T]
        have hF_lhs : ∫ ξ in hG.traceMap D ⁻¹' E, F ξ ∂μ =
            ∫ ω in hG.traceMap (hG.domTransport T D) ⁻¹' E', F' ω ∂μ := by
          rw [setIntegral_congr_set hset_ae]
          have hF_eq : (fun ξ => F ξ) = fun ξ => F' (motionFieldMap T ξ) := by
            funext ξ; dsimp [F']; rw [motionFieldMap_comp_symm]
          rw [hF_eq, ← setIntegral_map (hG.traceMap_measurable (hG.domTransport T D) hE')
            (hG.interiorTest_measurable (hG.domTransport T D) F' hF').aestronglyMeasurable
            hT_meas.aemeasurable, hμ_map]
        rw [hF_lhs, hPW.infVolLaw_cond_eq m hm (hG.domTransport T D) F' hF'
          (hG.traceMap (hG.domTransport T D) ⁻¹' E')
          (hG.exteriorEvent_of_trace (hG.domTransport T D) E' hE')]
        have hkm : Measurable (fun ω =>
            hG.condKernel (hG.domTransport T D) m (hG.traceMap (hG.domTransport T D) ω) F') :=
          (hG.condKernel_measurable (hG.domTransport T D) m F' hF').comp
            (hG.traceMap_measurable (hG.domTransport T D))
        have hstep : ∫ ω in hG.traceMap (hG.domTransport T D) ⁻¹' E',
            hG.condKernel (hG.domTransport T D) m (hG.traceMap (hG.domTransport T D) ω) F' ∂μ =
            ∫ ξ in (motionFieldMap T) ⁻¹' (hG.traceMap (hG.domTransport T D) ⁻¹' E'),
              hG.condKernel (hG.domTransport T D) m
                (hG.traceMap (hG.domTransport T D) (motionFieldMap T ξ)) F' ∂μ := by
          conv_lhs => rw [← hμ_map]
          exact setIntegral_map (hG.traceMap_measurable (hG.domTransport T D) hE')
            hkm.aestronglyMeasurable hT_meas.aemeasurable
        rw [hstep, ← setIntegral_congr_set hset_ae]
        refine setIntegral_congr_ae (hG.traceMap_measurable D hE) ?_
        filter_upwards [hinfVol_traceTransport m hm D T] with ξ hξ _
        rw [hξ]
      have hmp_π : MeasurePreserving (hG.traceMap D) μ π := ⟨hG.traceMap_measurable D, rfl⟩
      exact hmp_π.quasiMeasurePreserving.ae hae_π
    have hker_cov_crit : ∀ (T : EuclideanMotion) (D : hG.Domain)
        (F : TemperedField → ℝ), hG.IsInteriorTest D F →
        ∀ᵐ ξ ∂S.criticalLaw.toMeasure,
          hG.condKernel D S.mu_c (hG.traceMap D ξ) F =
          hG.condKernel (hG.domTransport T D) S.mu_c (hG.traceTransport D T (hG.traceMap D ξ))
            (fun ω => F (motionFieldMap T.symm ω)) := by
      intro T D F hF
      let L := hG.domEnclosing D T
      let μ_b := (S.torusLaw L b).toMeasure
      let D' := hG.domTransport T D
      letI : MeasurableSpace (hG.TraceSpace D) := hG.traceMeas D
      letI : MeasurableSpace (hG.TraceSpace D') := hG.traceMeas D'
      let F' : TemperedField → ℝ := fun ω => F (motionFieldMap T.symm ω)
      have hF' : hG.IsInteriorTest D' F' := hG.interiorTest_transport D T F hF
      obtain ⟨numC, denC, han, hrep_m, hac_m⟩ :=
        exists_condKernel_entire_rep S hG hStd b hb_high D T F hF
      obtain ⟨numC', denC', han', hrep_m', _⟩ :=
        exists_condKernel_entire_rep S hG hStd b hb_high D' T.symm F' hF'
      have hmp_D : MeasurePreserving (hG.traceMap D) μ_b (μ_b.map (hG.traceMap D)) :=
        ⟨hG.traceMap_measurable D, rfl⟩
      have han_μ : ∀ᵐ ξ ∂μ_b,
          AnalyticOnNhd ℂ (numC (hG.traceMap D ξ)) univ ∧
          AnalyticOnNhd ℂ (denC (hG.traceMap D ξ)) univ :=
        hmp_D.quasiMeasurePreserving.ae han
      have han'_μ : ∀ᵐ ξ ∂μ_b,
          AnalyticOnNhd ℂ (numC' (hG.traceTransport D T (hG.traceMap D ξ))) univ ∧
          AnalyticOnNhd ℂ (denC' (hG.traceTransport D T (hG.traceMap D ξ))) univ := by
        apply htorus_trace_transport T D (fun s' =>
          AnalyticOnNhd ℂ (numC' s') univ ∧ AnalyticOnNhd ℂ (denC' s') univ)
        rwa [hG.domEnclosing_symm D T] at han'
      have hden_muc : ∀ᵐ ξ ∂μ_b,
          0 < (denC (hG.traceMap D ξ) (S.mu_c : ℂ)).re ∧
          (hG.condKernel D S.mu_c (hG.traceMap D ξ) F : ℂ) *
              denC (hG.traceMap D ξ) (S.mu_c : ℂ) =
            numC (hG.traceMap D ξ) (S.mu_c : ℂ) :=
        (hmp_D.quasiMeasurePreserving.ae (hrep_m S.mu_c).1).and
          (hmp_D.quasiMeasurePreserving.ae (hrep_m S.mu_c).2)
      have hden'_muc : ∀ᵐ ξ ∂μ_b,
          0 < (denC' (hG.traceTransport D T (hG.traceMap D ξ)) (S.mu_c : ℂ)).re ∧
          (hG.condKernel D' S.mu_c (hG.traceTransport D T (hG.traceMap D ξ)) F' : ℂ) *
              denC' (hG.traceTransport D T (hG.traceMap D ξ)) (S.mu_c : ℂ) =
            numC' (hG.traceTransport D T (hG.traceMap D ξ)) (S.mu_c : ℂ) := by
        apply htorus_trace_transport T D (fun s' =>
          0 < (denC' s' (S.mu_c : ℂ)).re ∧
          (hG.condKernel D' S.mu_c s' F' : ℂ) * denC' s' (S.mu_c : ℂ) = numC' s' (S.mu_c : ℂ))
        have h1 := (hrep_m' S.mu_c).1.and (hrep_m' S.mu_c).2
        rwa [hG.domEnclosing_symm D T] at h1
      let mseq : ℕ → ℝ := fun n => b + 1 / ((n : ℝ) + 1)
      have hcross_all : ∀ᵐ ξ ∂μ_b, ∀ n : ℕ,
          numC (hG.traceMap D ξ) (mseq n : ℂ) *
            denC' (hG.traceTransport D T (hG.traceMap D ξ)) (mseq n : ℂ) =
          numC' (hG.traceTransport D T (hG.traceMap D ξ)) (mseq n : ℂ) *
            denC (hG.traceMap D ξ) (mseq n : ℂ) := by
        rw [ae_all_iff]
        intro n
        have hmn : hPW.m_PW < mseq n := by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          dsimp [mseq, b]; linarith
        have hcov_inf := hker_cov_inf T D (mseq n) hmn F hF
        let N_cov : Set (hG.TraceSpace D) :=
          {s | hG.condKernel D (mseq n) s F ≠ hG.condKernel D' (mseq n) (hG.traceTransport D T s) F'}
        have hN_cov_meas : MeasurableSet N_cov :=
          (measurableSet_eq_fun (hG.condKernel_measurable D (mseq n) F hF)
            ((hG.condKernel_measurable D' (mseq n) F' hF').comp (hG.traceTransport_measurable D T))).compl
        have hcov_tm : ∀ᵐ ξ ∂(S.torusLaw L (mseq n)).toMeasure,
            hG.condKernel D (mseq n) (hG.traceMap D ξ) F =
            hG.condKernel D' (mseq n) (hG.traceTransport D T (hG.traceMap D ξ)) F' := by
          refine ae_iff.mpr ?_
          have h0_inf : (hPW.infVolLaw (mseq n)).toMeasure (hG.traceMap D ⁻¹' N_cov) = 0 :=
            ae_iff.mp hcov_inf
          exact (hPW.infVolLaw_chart_equiv_torus (mseq n) hmn (hG.domChart D) L (hG.hdomChart_le D T)
            (hG.traceMap D ⁻¹' N_cov) (hG.domChart_traceEvent D N_cov hN_cov_meas)).mp h0_inf
        have hac_bm : μ_b ≪ (S.torusLaw L (mseq n)).toMeasure :=
          Measure.AbsolutelyContinuous.mk fun s hs hzero => (hac_m (mseq n) s hs).mp hzero
        have hcov_tb : ∀ᵐ ξ ∂μ_b,
            hG.condKernel D (mseq n) (hG.traceMap D ξ) F =
            hG.condKernel D' (mseq n) (hG.traceTransport D T (hG.traceMap D ξ)) F' :=
          hac_bm.ae_le hcov_tm
        have h1 := hmp_D.quasiMeasurePreserving.ae (hrep_m (mseq n)).2
        have h2 : ∀ᵐ ξ ∂μ_b,
            (hG.condKernel D' (mseq n) (hG.traceTransport D T (hG.traceMap D ξ)) F' : ℂ) *
              denC' (hG.traceTransport D T (hG.traceMap D ξ)) (mseq n : ℂ) =
            numC' (hG.traceTransport D T (hG.traceMap D ξ)) (mseq n : ℂ) := by
          apply htorus_trace_transport T D (fun s' =>
            (hG.condKernel D' (mseq n) s' F' : ℂ) * denC' s' (mseq n : ℂ) =
              numC' s' (mseq n : ℂ))
          have h' := (hrep_m' (mseq n)).2
          rwa [hG.domEnclosing_symm D T] at h'
        filter_upwards [hcov_tb, h1, h2] with ξ hcov hr1 hr2
        calc numC (hG.traceMap D ξ) (mseq n : ℂ) *
              denC' (hG.traceTransport D T (hG.traceMap D ξ)) (mseq n : ℂ)
            = ((hG.condKernel D (mseq n) (hG.traceMap D ξ) F : ℂ) *
                denC (hG.traceMap D ξ) (mseq n : ℂ)) *
              denC' (hG.traceTransport D T (hG.traceMap D ξ)) (mseq n : ℂ) := by rw [← hr1]
          _ = ((hG.condKernel D' (mseq n) (hG.traceTransport D T (hG.traceMap D ξ)) F' : ℂ) *
                denC' (hG.traceTransport D T (hG.traceMap D ξ)) (mseq n : ℂ)) *
              denC (hG.traceMap D ξ) (mseq n : ℂ) := by rw [hcov]; ring
          _ = numC' (hG.traceTransport D T (hG.traceMap D ξ)) (mseq n : ℂ) *
              denC (hG.traceMap D ξ) (mseq n : ℂ) := by rw [hr2]
      have hcov_tb_muc : ∀ᵐ ξ ∂μ_b,
          hG.condKernel D S.mu_c (hG.traceMap D ξ) F =
          hG.condKernel D' S.mu_c (hG.traceTransport D T (hG.traceMap D ξ)) F' := by
        have hmseq_tendsto : Tendsto (fun n : ℕ => (mseq n : ℂ)) atTop (𝓝[≠] (b : ℂ)) := by
          rw [tendsto_nhdsWithin_iff]
          constructor
          · have hreal : Tendsto mseq atTop (𝓝 b) := by
              have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
                tendsto_one_div_add_atTop_nhds_zero_nat
              simpa [mseq] using tendsto_const_nhds.add h0
            exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
          · refine Eventually.of_forall fun n => ?_
            simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
            dsimp [mseq]
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith
        filter_upwards [han_μ, han'_μ, hcross_all, hden_muc, hden'_muc] with ξ
          ⟨hn1, hd1⟩ ⟨hn2, hd2⟩ hcr ⟨hpos1, hrep1⟩ ⟨hpos2, hrep2⟩
        let LHS : ℂ → ℂ := fun z =>
          numC (hG.traceMap D ξ) z * denC' (hG.traceTransport D T (hG.traceMap D ξ)) z
        let RHS : ℂ → ℂ := fun z =>
          numC' (hG.traceTransport D T (hG.traceMap D ξ)) z * denC (hG.traceMap D ξ) z
        have hfreq : ∃ᶠ z in 𝓝[≠] (b : ℂ), LHS z = RHS z :=
          hmseq_tendsto.frequently (Frequently.of_forall hcr)
        have hEq_fun : LHS = RHS :=
          (hn1.mul hd2).eq_of_frequently_eq (hn2.mul hd1) hfreq
        have hEq_muc := congr_fun hEq_fun (S.mu_c : ℂ)
        dsimp [LHS, RHS] at hEq_muc
        rw [← hrep1, ← hrep2] at hEq_muc
        have hd1_ne : denC (hG.traceMap D ξ) (S.mu_c : ℂ) ≠ 0 := fun h => by
          rw [h, Complex.zero_re] at hpos1; exact lt_irrefl 0 hpos1
        have hd2_ne : denC' (hG.traceTransport D T (hG.traceMap D ξ)) (S.mu_c : ℂ) ≠ 0 := fun h => by
          rw [h, Complex.zero_re] at hpos2; exact lt_irrefl 0 hpos2
        have hEq_c : (hG.condKernel D S.mu_c (hG.traceMap D ξ) F : ℂ) =
            (hG.condKernel D' S.mu_c (hG.traceTransport D T (hG.traceMap D ξ)) F' : ℂ) := by
          have h1 : ((hG.condKernel D S.mu_c (hG.traceMap D ξ) F : ℂ) -
              (hG.condKernel D' S.mu_c (hG.traceTransport D T (hG.traceMap D ξ)) F' : ℂ)) *
              (denC (hG.traceMap D ξ) (S.mu_c : ℂ) *
                denC' (hG.traceTransport D T (hG.traceMap D ξ)) (S.mu_c : ℂ)) = 0 := by
            linear_combination hEq_muc
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (mul_ne_zero hd1_ne hd2_ne))
        exact Complex.ofReal_injective hEq_c
      -- Transfer from μ_b (torus L) to S.criticalLaw via chart equivalence on domChart D
      let N_muc : Set (hG.TraceSpace D) :=
        {s | hG.condKernel D S.mu_c s F ≠ hG.condKernel D' S.mu_c (hG.traceTransport D T s) F'}
      have hN_muc_meas : MeasurableSet N_muc :=
        (measurableSet_eq_fun (hG.condKernel_measurable D S.mu_c F hF)
          ((hG.condKernel_measurable D' S.mu_c F' hF').comp (hG.traceTransport_measurable D T))).compl
      have h0_Lb : μ_b (hG.traceMap D ⁻¹' N_muc) = 0 := ae_iff.mp hcov_tb_muc
      have hN_chart : hG.IsChartEvent (hG.domChart D) (hG.traceMap D ⁻¹' N_muc) :=
        hG.domChart_traceEvent D N_muc hN_muc_meas
      have h0_inf : (hPW.infVolLaw b).toMeasure (hG.traceMap D ⁻¹' N_muc) = 0 :=
        (hPW.infVolLaw_chart_equiv_torus b hb_PW (hG.domChart D) L (hG.hdomChart_le D T)
          _ hN_chart).mpr h0_Lb
      have h0_kU_b : (S.torusLaw (hG.chartEnclosing (hG.domChart D)) b).toMeasure (hG.traceMap D ⁻¹' N_muc) = 0 :=
        (hPW.infVolLaw_chart_equiv_torus b hb_PW (hG.domChart D) (hG.chartEnclosing (hG.domChart D))
          le_rfl _ hN_chart).mp h0_inf
      have h0_kU_muc : (S.torusLaw (hG.chartEnclosing (hG.domChart D)) S.mu_c).toMeasure (hG.traceMap D ⁻¹' N_muc) = 0 :=
        (htorus_equiv_mass (hG.chartEnclosing (hG.domChart D)) (hG.hchartEnclosing (hG.domChart D))
          b S.mu_c _ (hG.chartEvent_measurable _ _ hN_chart)).mp h0_kU_b
      exact ae_iff.mpr (hG.critical_locallyNormal (hG.domChart D) _ hN_chart h0_kU_muc)
    intro T
    -- Proved A5: local normality of pushforwardMotion T S.criticalLaw on every bounded chart U
    have hlocNorm : ∀ (U : hG.Chart) (E : Set TemperedField), hG.IsChartEvent U E →
        (S.torusLaw (hG.chartEnclosing U) S.mu_c).toMeasure E = 0 →
        (pushforwardMotion T S.criticalLaw).toMeasure E = 0 := by
      intro U E hEU h0_muc
      have hE_meas : MeasurableSet E := hG.chartEvent_measurable U E hEU
      have h0_b : (S.torusLaw (hG.chartEnclosing U) b).toMeasure E = 0 :=
        (htorus_equiv_mass (hG.chartEnclosing U) (hG.hchartEnclosing U) S.mu_c b E hE_meas).mp h0_muc
      have h0_inf : (hPW.infVolLaw b).toMeasure E = 0 :=
        (hPW.infVolLaw_chart_equiv_torus b hb_PW U (hG.chartEnclosing U) le_rfl E hEU).mpr h0_b
      have hmp : MeasurePreserving (motionFieldMap T) (hPW.infVolLaw b).toMeasure
          (hPW.infVolLaw b).toMeasure :=
        ⟨(motionFieldMap T).continuous.measurable, congr_arg Subtype.val (hinf_eucl b hb_PW T)⟩
      have h0_inf_pre : (hPW.infVolLaw b).toMeasure (motionFieldMap T ⁻¹' E) = 0 := by
        rw [← hmp.map_eq, Measure.map_apply hmp.measurable hE_meas] at h0_inf
        exact h0_inf
      let U₀ := hG.chartTransport T.symm U
      have hE₀_chart : hG.IsChartEvent U₀ (motionFieldMap T ⁻¹' E) := by
        simpa [U₀, euclideanMotion_symm_symm] using hG.chartEvent_transport U T.symm E hEU
      have hE₀_meas : MeasurableSet (motionFieldMap T ⁻¹' E) :=
        hG.chartEvent_measurable U₀ _ hE₀_chart
      have h0_U₀_b : (S.torusLaw (hG.chartEnclosing U₀) b).toMeasure (motionFieldMap T ⁻¹' E) = 0 :=
        (hPW.infVolLaw_chart_equiv_torus b hb_PW U₀ (hG.chartEnclosing U₀) le_rfl _ hE₀_chart).mp h0_inf_pre
      have h0_U₀_muc : (S.torusLaw (hG.chartEnclosing U₀) S.mu_c).toMeasure (motionFieldMap T ⁻¹' E) = 0 :=
        (htorus_equiv_mass (hG.chartEnclosing U₀) (hG.hchartEnclosing U₀) b S.mu_c _ hE₀_meas).mp h0_U₀_b
      have h0_crit : S.criticalLaw.toMeasure (motionFieldMap T ⁻¹' E) = 0 :=
        hG.critical_locallyNormal U₀ _ hE₀_chart h0_U₀_muc
      change (S.criticalLaw.toMeasure.map (motionFieldMap T)) E = 0
      rw [Measure.map_apply (motionFieldMap T).continuous.measurable hE_meas]
      exact h0_crit
    -- Proved A6: full exterior DLR conditional equations for pushforwardMotion T S.criticalLaw
    refine hG.uniqueness_gibbs_critical (pushforwardMotion T S.criticalLaw) hlocNorm ?_
    intro D F hF E hE_ext
    let D₀ := hG.domTransport T.symm D
    let F₀ : TemperedField → ℝ := fun ξ => F (motionFieldMap T ξ)
    have hT_D₀ : hG.domTransport T D₀ = D := by
      simpa [D₀, euclideanMotion_symm_symm] using hG.domTransport_symm D T.symm
    have hF₀ : hG.IsInteriorTest D₀ F₀ := by
      simpa [D₀, F₀, euclideanMotion_symm_symm] using hG.interiorTest_transport D T.symm F hF
    have hE₀_ext : hG.IsExteriorEvent D₀ (motionFieldMap T ⁻¹' E) := by
      simpa [D₀, euclideanMotion_symm_symm] using hG.exteriorEvent_transport D T.symm E hE_ext
    have hT_meas : Measurable (motionFieldMap T) := (motionFieldMap T).continuous.measurable
    have hE_meas : MeasurableSet E := hG.exteriorEvent_measurable D E hE_ext
    have hE₀_meas : MeasurableSet (motionFieldMap T ⁻¹' E) := hG.exteriorEvent_measurable D₀ _ hE₀_ext
    have hLHS : ∫ ω in E, F ω ∂(pushforwardMotion T S.criticalLaw).toMeasure =
        ∫ ξ in motionFieldMap T ⁻¹' E, F (motionFieldMap T ξ) ∂S.criticalLaw.toMeasure := by
      change ∫ ω in E, F ω ∂(S.criticalLaw.toMeasure.map (motionFieldMap T)) = _
      rw [setIntegral_map hE_meas (hG.interiorTest_measurable D F hF).aestronglyMeasurable
        hT_meas.aemeasurable]
    have hRHS : ∫ ω in E, hG.condKernel D S.mu_c (hG.traceMap D ω) F
          ∂(pushforwardMotion T S.criticalLaw).toMeasure =
        ∫ ξ in motionFieldMap T ⁻¹' E,
          hG.condKernel D S.mu_c (hG.traceMap D (motionFieldMap T ξ)) F
          ∂S.criticalLaw.toMeasure := by
      change ∫ ω in E, hG.condKernel D S.mu_c (hG.traceMap D ω) F
        ∂(S.criticalLaw.toMeasure.map (motionFieldMap T)) = _
      have hkm : Measurable (fun ω => hG.condKernel D S.mu_c (hG.traceMap D ω) F) :=
        (hG.condKernel_measurable D S.mu_c F hF).comp (hG.traceMap_measurable D)
      rw [setIntegral_map hE_meas hkm.aestronglyMeasurable hT_meas.aemeasurable]
    rw [hLHS, hRHS]
    have hcompat := hcrit_traceTransport D₀ T
    have hker := hker_cov_crit T D₀ F₀ hF₀
    have hgoal : ∀ (D₁ : hG.Domain) (hD : D₁ = D)
        (tr : hG.TraceSpace D₀ → hG.TraceSpace D₁)
        (hcompat' : ∀ᵐ ξ ∂S.criticalLaw.toMeasure, hG.traceMap D₁ (motionFieldMap T ξ) = tr (hG.traceMap D₀ ξ))
        (hker' : ∀ᵐ ξ ∂S.criticalLaw.toMeasure,
          hG.condKernel D₀ S.mu_c (hG.traceMap D₀ ξ) F₀ =
          hG.condKernel D₁ S.mu_c (tr (hG.traceMap D₀ ξ)) (fun ω => F₀ (motionFieldMap T.symm ω))),
        ∫ ξ in motionFieldMap T ⁻¹' E, F (motionFieldMap T ξ) ∂S.criticalLaw.toMeasure =
        ∫ ξ in motionFieldMap T ⁻¹' E,
          hG.condKernel D S.mu_c (hG.traceMap D (motionFieldMap T ξ)) F ∂S.criticalLaw.toMeasure := by
      intro D₁ hD; subst hD
      intro tr hcompat' hker'
      have hcond0 := hG.critical_cond_eq D₀ F₀ hF₀ (motionFieldMap T ⁻¹' E) hE₀_ext
      change ∫ ξ in motionFieldMap T ⁻¹' E, F₀ ξ ∂S.criticalLaw.toMeasure = _
      rw [hcond0]
      refine setIntegral_congr_ae hE₀_meas ?_
      filter_upwards [hcompat', hker'] with ξ hξ hk _
      rw [hk, ← hξ]
      have hF_cancel : (fun ω => F₀ (motionFieldMap T.symm ω)) = F := by
        funext ω; dsimp [F₀]; rw [motionFieldMap_symm_cancel]
      rw [hF_cancel]
    exact hgoal (hG.domTransport T D₀) hT_D₀ (hG.traceTransport D₀ T) hcompat hker
  -- Part 2: Reflection positivity of S.criticalLaw
  obtain ⟨st1⟩ := step1_transfer S hZ hK hH hG
  let e0 : E3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  have hRP_coord0 : ∀ (P : FieldPoly),
      P.SupportedIn (openHalfSpace 0 e0) →
      0 ≤ ∫ ξ : TemperedField,
        P.eval ξ * (P.transform (planeReflection 0 e0)).eval ξ ∂S.criticalLaw.toMeasure := by
    intro P hPsupp
    obtain ⟨k_seq, n_seq, hk_top, hn_top, _, _, hpoly_lim⟩ := st1.hlattice_diag
    have hcomp_P : ∀ k j, HasCompactSupport (P.tests k j : E3 → ℝ) := fun k j => (hPsupp k j).1
    have hcomp_PR : ∀ k j, HasCompactSupport ((P.transform (planeReflection 0 e0)).tests k j : E3 → ℝ) :=
      fun k j => motionTest_hasCompactSupport (planeReflection 0 e0) (hcomp_P k j)
    let PQ := fieldPolyMul P (P.transform (planeReflection 0 e0))
    have hlim := hpoly_lim PQ (fieldPolyMul_compact P _ hcomp_P hcomp_PR)
    have hlim_eq : ∫ ξ, PQ.eval ξ ∂S.criticalLaw.toMeasure =
        ∫ ξ, P.eval ξ * (P.transform (planeReflection 0 e0)).eval ξ ∂S.criticalLaw.toMeasure :=
      integral_congr_ae (Eventually.of_forall fun ξ => fieldPolyMul_eval P _ ξ)
    rw [← hlim_eq]
    have hex_M : ∃ M : ℝ, 0 < M ∧ ∀ k j (x : E3), P.tests k j x ≠ 0 → supNorm x < M := by
      let U : Set E3 := ⋃ (k : Fin P.terms) (j : Fin (P.deg k)), tsupport (P.tests k j : E3 → ℝ)
      have hU_comp : IsCompact U :=
        isCompact_iUnion fun k => isCompact_iUnion fun j => (hcomp_P k j).isCompact
      obtain ⟨M, hM⟩ := hU_comp.isBounded.subset_closedBall (0 : E3)
      refine ⟨max M 0 + 1, by positivity, fun k j x hx => ?_⟩
      have hxU : x ∈ U := mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨j, subset_tsupport _ hx⟩⟩
      have hxB := hM hxU
      rw [Metric.mem_closedBall, dist_zero_right] at hxB
      exact lt_of_le_of_lt ((supNorm_le_norm x).trans (hxB.trans (le_max_left M 0))) (by linarith)
    obtain ⟨M, hM_pos, hM_bound⟩ := hex_M
    have hev_nonneg : ∀ᶠ m in atTop,
        0 ≤ ∫ φ, (∑ k : Fin PQ.terms, PQ.coeff k *
            ∏ j : Fin (PQ.deg k), latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (PQ.tests k j) φ)
          ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))) := by
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt M
      filter_upwards [Filter.tendsto_atTop.mp hk_top (K₀ + 2)] with m hm
      set n := n_seq m
      set hL := dyadicHalf (k_seq m)
      have hL_ge : M < (evenSide hL : ℝ) / 2 := by
        have h1 : evenSide hL = 2 * 2 ^ (k_seq m) := by
          dsimp [hL, evenSide, dyadicHalf]
          have : 1 ≤ 2 ^ (k_seq m) := Nat.one_le_pow _ _ (by norm_num)
          omega
        rw [h1]
        have h2 : (K₀ : ℝ) < (2 ^ (k_seq m) : ℝ) := by
          have hk_lt : K₀ < k_seq m := by omega
          have hpow : k_seq m < 2 ^ (k_seq m) := Nat.lt_two_pow_self
          exact_mod_cast hk_lt.trans hpow
        push_cast; linarith
      have hsupp_lat : ∀ (k : Fin P.terms) (j : Fin (P.deg k)) (x : LatSite n hL),
          P.tests k j (sitePos n hL x) ≠ 0 → x ∈ latticePosHalf0 n hL := by
        intro k j x hx
        have hpos0 : 0 < (sitePos n hL x) 0 := by
          have hmem : sitePos n hL x ∈ openHalfSpace 0 e0 :=
            (hPsupp k j).2 (subset_tsupport _ hx)
          simpa [openHalfSpace, e0, EuclideanSpace.inner_single_right] using hmem
        have hsc_pos : 0 < shortestCoord (sideCount n hL) (x 0) := by
          simp only [sitePos, WithLp.ofLp_toLp] at hpos0
          have hmpos := mesh_pos n
          have : (0 : ℝ) < (shortestCoord (sideCount n hL) (x 0) : ℝ) := by nlinarith
          exact_mod_cast this
        unfold shortestCoord at hsc_pos
        split_ifs at hsc_pos with hlt
        · exact ⟨by omega, hlt⟩
        · have hxlt : (x 0).val < sideCount n hL := ZMod.val_lt (x 0)
          omega
      have hsmear_refl : ∀ (k : Fin P.terms) (j : Fin (P.deg k)) (φ : LatSite n hL → ℝ),
          latticeSmear n hL (motionTest (planeReflection 0 e0) (P.tests k j)) φ =
            latticeSmear n hL (P.tests k j) (fun x => φ (latticeReflect0 n hL x)) := by
        intro k j φ
        unfold latticeSmear
        congr 1
        let e : LatSite n hL ≃ LatSite n hL :=
          { toFun := latticeReflect0 n hL
            invFun := latticeReflect0 n hL
            left_inv := fun x => by
              ext i; by_cases hi : i = 0 <;> simp [latticeReflect0, hi]
            right_inv := fun x => by
              ext i; by_cases hi : i = 0 <;> simp [latticeReflect0, hi] }
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp [e]
        congr 1
        rw [motionTest_apply, planeReflection_symm_eq_apply he0_norm,
          planeReflection_symm_apply he0_norm]
        by_cases hmid : 2 * (x 0).val = sideCount n hL
        · have hsc : shortestCoord (sideCount n hL) (x 0) = -((sideCount n hL / 2 : ℕ) : ℤ) := by
            unfold shortestCoord
            have hnot : ¬ (2 * (x 0).val < sideCount n hL) := by omega
            simp only [hnot, ↓reduceIte]
            have hdiv : (x 0).val = sideCount n hL / 2 := by omega
            have heven : sideCount n hL = 2 * (sideCount n hL / 2) := by omega
            omega
          have hrefl_fix : latticeReflect0 n hL x = x := by
            ext i; by_cases hi : i = 0
            · subst hi; simp only [latticeReflect0, ↓reduceIte]
              apply ZMod.val_injective
              have hne : x 0 ≠ 0 := by
                intro h0; rw [h0, ZMod.val_zero] at hmid
                have : 0 < sideCount n hL := Nat.pos_of_ne_zero (NeZero.ne _)
                omega
              rw [ZMod.neg_val, if_neg hne]; omega
            · simp [latticeReflect0, hi]
          rw [hrefl_fix]
          have hcoord0 : (sitePos n hL x) 0 = -((evenSide hL : ℝ) / 2) := by
            simp only [sitePos, WithLp.ofLp_toLp, hsc]
            have h2 : sideCount n hL / 2 = (hL + 1) * 2 ^ n := by
              have hsc_eq : sideCount n hL = 2 * ((hL + 1) * 2 ^ n) := by
                unfold sideCount evenSide; ring
              omega
            rw [h2]
            unfold mesh evenSide
            push_cast
            have hinv : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
              rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
            calc (2 : ℝ) ^ (-(n : ℤ)) * -(((hL : ℝ) + 1) * (2 : ℝ) ^ n)
                = -(((hL : ℝ) + 1) * ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n)) := by ring
              _ = -((hL : ℝ) + 1) := by rw [hinv, mul_one]
              _ = -(2 * ((hL : ℝ) + 1) / 2) := by ring
          have hleft0 : P.tests k j (sitePos n hL x -
              (2 * inner ℝ (sitePos n hL x - 0) e0) • e0) = 0 := by
            by_contra hne
            have hlt := hM_bound k j _ hne
            have hge : (evenSide hL : ℝ) / 2 ≤
                supNorm (sitePos n hL x - (2 * inner ℝ (sitePos n hL x - 0) e0) • e0) := by
              have hc : (sitePos n hL x - (2 * inner ℝ (sitePos n hL x - 0) e0) • e0) 0 =
                  (evenSide hL : ℝ) / 2 := by
                have he00 : e0 0 = 1 := by simp [e0]
                have hinner0 : inner ℝ (sitePos n hL x - 0) e0 = (sitePos n hL x) 0 := by
                  simp [sub_zero, e0, EuclideanSpace.inner_single_right]
                simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hinner0, he00, mul_one,
                  hcoord0]
                ring
              have habs : |(sitePos n hL x - (2 * inner ℝ (sitePos n hL x - 0) e0) • e0) 0| ≤
                  supNorm (sitePos n hL x - (2 * inner ℝ (sitePos n hL x - 0) e0) • e0) :=
                le_max_left _ _
              rw [hc, abs_of_nonneg (by positivity)] at habs
              exact habs
            linarith
          have hright0 : P.tests k j (sitePos n hL x) = 0 := by
            by_contra hne
            have hlt := hM_bound k j _ hne
            have hge : (evenSide hL : ℝ) / 2 ≤ supNorm (sitePos n hL x) := by
              have habs : |(sitePos n hL x) 0| ≤ supNorm (sitePos n hL x) := le_max_left _ _
              rw [hcoord0, abs_neg, abs_of_nonneg (by positivity)] at habs
              exact habs
            linarith
          rw [hleft0, hright0]
        · congr 1
          ext i
          by_cases hi : i = 0
          · subst hi
            have hsc_neg : shortestCoord (sideCount n hL) (-(x 0)) =
                -shortestCoord (sideCount n hL) (x 0) := by
              by_cases h0 : x 0 = 0
              · rw [h0, neg_zero]
                have hpos : 0 < sideCount n hL := Nat.pos_of_ne_zero (NeZero.ne _)
                simp [shortestCoord, hpos]
              · have hneg_val : (-(x 0)).val = sideCount n hL - (x 0).val := by
                  rw [ZMod.neg_val, if_neg h0]
                have hxlt : (x 0).val < sideCount n hL := ZMod.val_lt (x 0)
                have hxpos : 0 < (x 0).val :=
                  Nat.pos_of_ne_zero (fun h => h0 ((ZMod.val_eq_zero (x 0)).mp h))
                unfold shortestCoord
                rw [hneg_val]
                split_ifs with h1 h2 <;> omega
            have he00 : e0 0 = 1 := by simp [e0]
            have hinner0 : inner ℝ (sitePos n hL (latticeReflect0 n hL x) - 0) e0 =
                (sitePos n hL (latticeReflect0 n hL x)) 0 := by
              simp [sub_zero, e0, EuclideanSpace.inner_single_right]
            change (sitePos n hL (latticeReflect0 n hL x)) 0 -
                2 * inner ℝ (sitePos n hL (latticeReflect0 n hL x) - 0) e0 * e0 0 =
                (sitePos n hL x) 0
            rw [hinner0, he00, mul_one]
            simp only [sitePos, WithLp.ofLp_toLp, latticeReflect0, ↓reduceIte, hsc_neg, Int.cast_neg]
            ring
          · have he0i : e0 i = 0 := by
              simp [e0, EuclideanSpace.basisFun_apply]
              exact hi
            change (sitePos n hL (latticeReflect0 n hL x)) i -
                2 * inner ℝ (sitePos n hL (latticeReflect0 n hL x) - 0) e0 * e0 i =
                (sitePos n hL x) i
            rw [he0i, mul_zero, sub_zero]
            simp only [sitePos, WithLp.ofLp_toLp, latticeReflect0, if_neg hi]
      have hfun_eq : (fun φ : LatSite n hL → ℝ =>
          ∑ k : Fin PQ.terms, PQ.coeff k *
            ∏ j : Fin (PQ.deg k), latticeSmear n hL (PQ.tests k j) φ) =
          fun φ =>
            (∑ k : Fin P.terms, P.coeff k * ∏ j : Fin (P.deg k), latticeSmear n hL (P.tests k j) φ) *
            (∑ k : Fin P.terms, P.coeff k *
              ∏ j : Fin (P.deg k), latticeSmear n hL (P.tests k j) (fun x => φ (latticeReflect0 n hL x))) := by
        funext φ
        rw [fieldPolyMul_evalLat]
        congr 1
        dsimp [FieldPoly.transform]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun j _ => hsmear_refl k j φ
      rw [hfun_eq]
      exact lattice_reflection_positivity_coord0 n hL S.lam (S.b_c n) S.hlam P hsupp_lat
    exact ge_of_tendsto hlim hev_nonneg
  have hRP_crit : IsReflectionPositive S.criticalLaw := by
    intro x₀ v hv P hPsupp
    obtain ⟨Q, hQ⟩ := exists_rot_map_unit he0_norm hv
    let T : EuclideanMotion := ⟨Q, x₀⟩
    let P₀ : FieldPoly := P.transform T.symm
    have hP₀_supp : P₀.SupportedIn (openHalfSpace 0 e0) := by
      intro k j
      refine ⟨motionTest_hasCompactSupport T.symm (hPsupp k j).1, ?_⟩
      intro x hx
      have hmem := motionTest_tsupport_subset T.symm (hPsupp k j).2 hx
      obtain ⟨y, hy, rfl⟩ := hmem
      simp only [openHalfSpace, mem_setOf_eq, sub_zero] at hy ⊢
      have h1 : T.symm.apply y = Q.symm (y - x₀) := by
        simp [T, EuclideanMotion.symm, EuclideanMotion.apply, map_sub, sub_eq_add_neg]
      rw [h1]
      have hinner : inner ℝ (Q.symm (y - x₀)) e0 = inner ℝ (y - x₀) v := by
        rw [← Q.inner_map_map (Q.symm (y - x₀)) e0, LinearIsometryEquiv.apply_symm_apply, hQ]
      rw [hinner]
      exact hy
    have hconj : ∀ x : E3,
        T.apply ((planeReflection 0 e0).apply (T.symm.apply x)) = (planeReflection x₀ v).apply x := by
      intro x
      rw [planeReflection_symm_apply he0_norm, planeReflection_symm_apply hv]
      have h1 : T.symm.apply x = Q.symm (x - x₀) := by
        simp [T, EuclideanMotion.symm, EuclideanMotion.apply, map_sub, sub_eq_add_neg]
      rw [h1, sub_zero]
      have h2 : inner ℝ (Q.symm (x - x₀)) e0 = inner ℝ (x - x₀) v := by
        rw [← Q.inner_map_map (Q.symm (x - x₀)) e0, LinearIsometryEquiv.apply_symm_apply, hQ]
      rw [h2]
      simp only [T, EuclideanMotion.apply, map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply, hQ]
      abel
    have hconj_test : ∀ f : RealTest,
        motionTest T.symm (motionTest (planeReflection x₀ v) f) =
          motionTest (planeReflection 0 e0) (motionTest T.symm f) := by
      intro f; ext x
      rw [motionTest_apply, motionTest_apply, motionTest_apply, motionTest_apply,
        planeReflection_symm_eq_apply hv, planeReflection_symm_eq_apply he0_norm,
        euclideanMotion_symm_symm, ← hconj, euclideanMotion_apply_symm]
    have hmp : MeasurePreserving (motionFieldMap T) S.criticalLaw.toMeasure
        S.criticalLaw.toMeasure :=
      ⟨(motionFieldMap T).continuous.measurable, congr_arg Subtype.val (hEucl_crit T)⟩
    have hRP0 := hRP_coord0 P₀ hP₀_supp
    have heq_int : ∫ ξ, P₀.eval ξ * (P₀.transform (planeReflection 0 e0)).eval ξ ∂S.criticalLaw.toMeasure =
        ∫ ξ, P.eval ξ * (P.transform (planeReflection x₀ v)).eval ξ ∂S.criticalLaw.toMeasure := by
      have h1 : ∀ ξ : TemperedField,
          P₀.eval ξ * (P₀.transform (planeReflection 0 e0)).eval ξ =
          P.eval (motionFieldMap T ξ) *
            (P.transform (planeReflection x₀ v)).eval (motionFieldMap T ξ) := by
        intro ξ
        congr 1
        dsimp [FieldPoly.eval, FieldPoly.transform, P₀]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [motionFieldMap_apply, hconj_test]
      simp_rw [h1]
      have hcont : Continuous (fun ξ : TemperedField =>
          P.eval ξ * (P.transform (planeReflection x₀ v)).eval ξ) := by
        unfold FieldPoly.eval
        fun_prop (disch := exact continuous_eval_field _)
      have hmap_eq := integral_map (μ := S.criticalLaw.toMeasure) hmp.measurable.aemeasurable
        hcont.aestronglyMeasurable
      rw [hmp.map_eq] at hmap_eq
      exact hmap_eq.symm
    linarith
  -- Part 3: Accumulation laws inherit Euclidean invariance and reflection positivity
  refine ⟨hEucl_crit, hRP_crit, ?_⟩
  intro G hrepG ν hacc
  have hA_eq : ∀ r : ℝ, cubeAverage G r = cubeAverage st1.G r :=
    (cubeAverage_eq_of_representsCovDensity hrepG st1.hrep).2
  have hacc_st1 : IsAccumulationLaw S.criticalLaw (fun r => Real.sqrt (cubeAverage st1.G r)) ν := by
    obtain ⟨R, hR, hRtop, hlim⟩ := hacc
    refine ⟨R, hR, hRtop, ?_⟩
    simpa only [hA_eq] using hlim
  obtain ⟨R, hR, hRtop, hlim⟩ := hacc_st1
  have hEucl_rescaled : ∀ (r : ℝ) (hr : 0 < r) (s : ℝ),
      IsEuclideanInvariant (rescaledFieldLaw S.criticalLaw r hr s) := by
    intro r hr s T
    let T_r : EuclideanMotion := ⟨T.rot, r • T.shift⟩
    have hcomm_test : ∀ f : RealTest,
        motionTest T_r.symm (dilateTest r hr f) = dilateTest r hr (motionTest T.symm f) := by
      intro f; ext x
      rw [motionTest_apply, dilateTest_apply, dilateTest_apply, motionTest_apply,
        euclideanMotion_symm_symm, euclideanMotion_symm_symm]
      congr 2
      simp only [T_r, EuclideanMotion.apply, map_smul, smul_add, smul_smul,
        inv_mul_cancel₀ hr.ne', one_smul]
    have hcomm_field : ∀ ξ : TemperedField,
        motionFieldMap T (scaleFieldMap r hr s ξ) = scaleFieldMap r hr s (motionFieldMap T_r ξ) := by
      intro ξ; ext f
      change s⁻¹ * ξ (dilateTest r hr (motionTest T.symm f)) =
        s⁻¹ * ξ (motionTest T_r.symm (dilateTest r hr f))
      rw [hcomm_test]
    apply Subtype.ext
    change ((S.criticalLaw.toMeasure.map (scaleFieldMap r hr s)).map (motionFieldMap T)) =
      S.criticalLaw.toMeasure.map (scaleFieldMap r hr s)
    rw [Measure.map_map (motionFieldMap T).continuous.measurable
      (scaleFieldMap r hr s).continuous.measurable]
    have hcomp_eq : (motionFieldMap T) ∘ (scaleFieldMap r hr s) =
        (scaleFieldMap r hr s) ∘ (motionFieldMap T_r) := funext hcomm_field
    rw [hcomp_eq, ← Measure.map_map (scaleFieldMap r hr s).continuous.measurable
      (motionFieldMap T_r).continuous.measurable]
    have hTr_map : S.criticalLaw.toMeasure.map (motionFieldMap T_r) = S.criticalLaw.toMeasure :=
      congr_arg Subtype.val (hEucl_crit T_r)
    rw [hTr_map]
  -- Tightness of the rescaled sequence from rescaled_variance_L1_L2_bound_A + hStd.minlos_levy_tight
  have htight_seq : IsTightMeasureSet (Set.range (fun j =>
      (rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j))
        (Real.sqrt (cubeAverage st1.G (R j))) : Measure TemperedField))) := by
    obtain ⟨C, _, hC⟩ := rescaled_variance_L1_L2_bound_A S st1
    let μ_seq : ULift ℕ → FieldLaw := fun j =>
      rescaledFieldLaw S.criticalLaw (R j.down) (lt_of_lt_of_le zero_lt_one (hR j.down))
        (Real.sqrt (cubeAverage st1.G (R j.down)))
    have htight_u := (hStd.minlos_levy_tight μ_seq C
      (fun j f => memLp_rescaled (lt_of_lt_of_le zero_lt_one (hR j.down)) (st1.hmemLp 2 _))
      (fun j f => by rw [fieldMean_rescaled, st1.hmean_zero, mul_zero])
      (fun j f => hC (R j.down) (hR j.down) f)).1
    have hrange_eq : Set.range (fun j : ULift ℕ => (μ_seq j : Measure TemperedField)) =
        Set.range (fun j : ℕ =>
          (rescaledFieldLaw S.criticalLaw (R j) (lt_of_lt_of_le zero_lt_one (hR j))
            (Real.sqrt (cubeAverage st1.G (R j))) : Measure TemperedField)) := by
      ext m; constructor
      · rintro ⟨⟨j⟩, rfl⟩; exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨⟨j⟩, rfl⟩
    rwa [hrange_eq] at htight_u
  have hEucl_ν : IsEuclideanInvariant ν := fun T =>
    pushforwardMotion_eq_of_tight_tendsto htight_seq hlim
      (fun j => hEucl_rescaled (R j) (lt_of_lt_of_le zero_lt_one (hR j)) _ T)
  obtain ⟨d⟩ := accumulation_limit_data_A S hZ hK hH hG st1 ν R hR hRtop hlim
  have hRP_ν : IsReflectionPositive ν := by
    intro x₀ v hv P hPsupp
    have hcomp_P : ∀ k j, HasCompactSupport (P.tests k j : E3 → ℝ) := fun k j => (hPsupp k j).1
    have hcomp_PR : ∀ k j, HasCompactSupport ((P.transform (planeReflection x₀ v)).tests k j : E3 → ℝ) :=
      fun k j => motionTest_hasCompactSupport (planeReflection x₀ v) (hcomp_P k j)
    let PQ := fieldPolyMul P (P.transform (planeReflection x₀ v))
    have hlim_PQ := d.hmoment_tendsto PQ (fieldPolyMul_compact P _ hcomp_P hcomp_PR)
    have hlim_eq : ∫ ξ, PQ.eval ξ ∂ν.toMeasure =
        ∫ ξ, P.eval ξ * (P.transform (planeReflection x₀ v)).eval ξ ∂ν.toMeasure :=
      integral_congr_ae (Eventually.of_forall fun ξ => fieldPolyMul_eval P _ ξ)
    rw [← hlim_eq]
    refine ge_of_tendsto hlim_PQ (Eventually.of_forall fun j => ?_)
    let r := R j
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (hR j)
    let s := Real.sqrt (cubeAverage st1.G r)
    have hPQ_eval : ∫ ξ, PQ.eval ξ ∂(rescaledFieldLaw S.criticalLaw r hr s).toMeasure =
        ∫ ξ, PQ.eval (scaleFieldMap r hr s ξ) ∂S.criticalLaw.toMeasure := by
      change ∫ ξ, PQ.eval ξ ∂(S.criticalLaw.toMeasure.map (scaleFieldMap r hr s)) = _
      have hPQ_cont : Continuous PQ.eval := by
        unfold FieldPoly.eval
        fun_prop (disch := exact continuous_eval_field _)
      exact integral_map (scaleFieldMap r hr s).continuous.measurable.aemeasurable
        hPQ_cont.aestronglyMeasurable
    rw [hPQ_eval]
    let P_j : FieldPoly :=
      { terms := P.terms
        coeff := fun k => P.coeff k * (s⁻¹) ^ (P.deg k)
        deg := P.deg
        tests := fun k l => dilateTest r hr (P.tests k l) }
    have hP_j_supp : P_j.SupportedIn (openHalfSpace (r • x₀) v) := by
      intro k l
      refine ⟨dilateTest_hasCompactSupport hr (hPsupp k l).1, ?_⟩
      intro x hx
      have hsub : tsupport (dilateTest r hr (P.tests k l) : E3 → ℝ) ⊆
          (fun y : E3 => r⁻¹ • y) ⁻¹' tsupport (P.tests k l : E3 → ℝ) := by
        have hEq : (dilateTest r hr (P.tests k l) : E3 → ℝ) =
            fun y => r ^ (-3 : ℝ) * (P.tests k l) (r⁻¹ • y) :=
          funext fun y => dilateTest_apply r hr (P.tests k l) y
        rw [hEq]
        refine (tsupport_mul_subset_right (f := fun _ : E3 => r ^ (-3 : ℝ))
          (g := fun y : E3 => (P.tests k l) (r⁻¹ • y))).trans ?_
        exact tsupport_comp_subset_preimage (P.tests k l : E3 → ℝ) (continuous_const_smul r⁻¹)
      have hmem : r⁻¹ • x ∈ openHalfSpace x₀ v := (hPsupp k l).2 (hsub hx)
      simp only [openHalfSpace, mem_setOf_eq] at hmem ⊢
      have hsm : x - r • x₀ = r • (r⁻¹ • x - x₀) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      rw [hsm, inner_smul_left]
      exact mul_pos hr hmem
    have hcomm_refl : ∀ f : RealTest,
        dilateTest r hr (motionTest (planeReflection x₀ v) f) =
          motionTest (planeReflection (r • x₀) v) (dilateTest r hr f) := by
      intro f; ext x
      rw [dilateTest_apply, motionTest_apply, motionTest_apply, dilateTest_apply,
        planeReflection_symm_eq_apply hv, planeReflection_symm_eq_apply hv,
        planeReflection_symm_apply hv, planeReflection_symm_apply hv]
      congr 2
      have h1 : inner ℝ (x - r • x₀) v = r * inner ℝ (r⁻¹ • x - x₀) v := by
        rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left]
        simp only [starRingEnd_apply, star_trivial]
        have hrne : r ≠ 0 := hr.ne'
        field_simp
      rw [h1, smul_sub, smul_smul]
      congr 1
      have hcoeff : 2 * inner ℝ (r⁻¹ • x - x₀) v =
          r⁻¹ * (2 * (r * inner ℝ (r⁻¹ • x - x₀) v)) := by
        have hrne : r ≠ 0 := hr.ne'
        field_simp
      rw [hcoeff]
    have hident : ∀ ξ : TemperedField,
        PQ.eval (scaleFieldMap r hr s ξ) =
          P_j.eval ξ * (P_j.transform (planeReflection (r • x₀) v)).eval ξ := by
      intro ξ
      rw [fieldPolyMul_eval]
      congr 1
      · unfold FieldPoly.eval P_j
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [scaleFieldMap_apply]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
      · unfold FieldPoly.eval FieldPoly.transform P_j
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [scaleFieldMap_apply, hcomm_refl]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
    simp_rw [hident]
    exact hRP_crit (r • x₀) v hv P_j hP_j_supp
  exact ⟨hEucl_ν, hRP_ν⟩

/-- Any Euclidean-invariant field law `ν` with covariance density `G_ν` admits a radial
covariance density `k : ℝ → ℝ` agreeing with `G_ν` a.e. (`G_ν x = k ‖x‖` a.e.). -/
theorem exists_radial_cov_density
    {ν : FieldLaw} {G_ν : E3 → ℝ}
    (hEucl : IsEuclideanInvariant ν)
    (hrep : RepresentsCovDensity ν G_ν)
    (hbound : ∃ C : ℝ, 0 < C ∧
      ∀ᵐ x : E3 ∂volume,
        0 ≤ G_ν x ∧
        (‖x‖ ≤ 1 → G_ν x ≤ C * ‖x‖ ^ (-(3 / 2 : ℝ))) ∧
        (1 ≤ ‖x‖ → G_ν x ≤ C / ‖x‖)) :
    ∃ k : ℝ → ℝ,
      RepresentsCovDensity ν (fun x => k ‖x‖) ∧
      (∀ᵐ x : E3 ∂volume, G_ν x = k ‖x‖) ∧
      (∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ, 0 < t →
          0 ≤ k t ∧ (t ≤ 1 → k t ≤ C * t ^ (-(3 / 2 : ℝ))) ∧ (1 ≤ t → k t ≤ C / t)) := by
  -- Step 1: Rotation invariance of G_ν a.e.
  have hrot_ae : ∀ Q : E3 ≃ₗᵢ[ℝ] E3, ∀ᵐ x : E3 ∂volume, G_ν (Q x) = G_ν x := by
    intro Q
    let T : EuclideanMotion := ⟨Q, 0⟩
    have hmpQ : MeasurePreserving Q volume volume := Q.measurePreserving
    have hlocQ : LocallyIntegrable (fun x : E3 => G_ν (Q x)) volume := by
      intro x
      obtain ⟨s, hs, hint⟩ := hrep.1 (Q x)
      refine ⟨Q ⁻¹' s, Q.continuous.continuousAt.preimage_mem_nhds hs, ?_⟩
      exact (hmpQ.integrableOn_comp_preimage Q.toHomeomorph.measurableEmbedding).mpr hint
    refine ae_eq_of_double_integral_eq hlocQ hrep.1 fun f h _ _ => ?_
    have hcov_eq : fieldCov ν (motionTest T f) (motionTest T h) = fieldCov ν f h := by
      have hmpT : MeasurePreserving (motionFieldMap T.symm) ν.toMeasure ν.toMeasure :=
        ⟨(motionFieldMap T.symm).continuous.measurable, congr_arg Subtype.val (hEucl T.symm)⟩
      have hmean_eq : ∀ g : RealTest, fieldMean ν (motionTest T g) = fieldMean ν g := fun g => by
        unfold fieldMean
        have h := integral_map (μ := ν.toMeasure) hmpT.measurable.aemeasurable
          (continuous_eval_field g).aestronglyMeasurable
        rw [hmpT.map_eq] at h
        simpa [motionFieldMap_apply, euclideanMotion_symm_symm] using h.symm
      unfold fieldCov
      rw [hmean_eq f, hmean_eq h]
      have hcont : Continuous (fun ξ : TemperedField =>
          (ξ f - fieldMean ν f) * (ξ h - fieldMean ν h)) :=
        ((continuous_eval_field f).sub continuous_const).mul
          ((continuous_eval_field h).sub continuous_const)
      have h2 := integral_map (μ := ν.toMeasure) hmpT.measurable.aemeasurable
        hcont.aestronglyMeasurable
      rw [hmpT.map_eq] at h2
      simpa [motionFieldMap_apply, euclideanMotion_symm_symm] using h2.symm
    rw [← hrep.2 f h, ← hcov_eq, hrep.2 (motionTest T f) (motionTest T h)]
    have hQ_int : ∀ F : E3 → ℝ, ∫ x : E3, F (Q x) = ∫ x : E3, F x := fun F =>
      hmpQ.integral_comp Q.toHomeomorph.measurableEmbedding F
    rw [← hQ_int (fun x => ∫ y : E3, motionTest T f x * motionTest T h y * G_ν (x - y))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← hQ_int (fun y => motionTest T f (Q x) * motionTest T h y * G_ν (Q x - y))]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hfx : motionTest T f (Q x) = f x := by
      rw [motionTest_apply]; simp [T, EuclideanMotion.symm, EuclideanMotion.apply]
    have hhy : motionTest T h (Q y) = h y := by
      rw [motionTest_apply]; simp [T, EuclideanMotion.symm, EuclideanMotion.apply]
    rw [hfx, hhy, ← map_sub]
  -- Step 2: Ball averages g n x = ⨍ y in closedBall x (1 / (n + 1)), G_ν y
  let g : ℕ → E3 → ℝ := fun n x =>
    ⨍ y in Metric.closedBall x (1 / ((n : ℝ) + 1)), G_ν y ∂volume
  have hg_tendsto : ∀ᵐ x : E3 ∂volume, Tendsto (fun n => g n x) atTop (𝓝 (G_ν x)) := by
    have hld := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure E3)) hrep.1 1
    filter_upwards [hld] with x hx
    refine hx (ι := ℕ) (l := atTop) (fun _ => x) (fun n => 1 / ((n : ℝ) + 1)) ?_
      (Eventually.of_forall fun n => ?_)
    · rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => mem_Ioi.mpr (by positivity)⟩
    · simp only [one_mul, Metric.mem_closedBall, dist_self]; positivity
  -- Step 3: Each g n is EVERYWHERE rotation-invariant!
  have hg_rot : ∀ (n : ℕ) (Q : E3 ≃ₗᵢ[ℝ] E3) (x : E3), g n (Q x) = g n x := by
    intro n Q x
    dsimp [g]
    have hmpQ : MeasurePreserving Q volume volume := Q.measurePreserving
    have hpre : Q ⁻¹' Metric.closedBall (Q x) (1 / ((n : ℝ) + 1)) =
        Metric.closedBall x (1 / ((n : ℝ) + 1)) := by
      ext y; simp [Metric.mem_closedBall, Q.isometry.dist_eq]
    have hmeas_eq : volume (Metric.closedBall (Q x) (1 / ((n : ℝ) + 1))) =
        volume (Metric.closedBall x (1 / ((n : ℝ) + 1))) := by
      rw [← hpre, hmpQ.measure_preimage (MeasurableSet.nullMeasurableSet Metric.isClosed_closedBall.measurableSet)]
    rw [setAverage_eq, setAverage_eq, measureReal_def, measureReal_def, hmeas_eq]
    congr 1
    rw [← hmpQ.setIntegral_preimage_emb Q.toHomeomorph.measurableEmbedding G_ν
      (Metric.closedBall (Q x) (1 / ((n : ℝ) + 1))), hpre]
    exact setIntegral_congr_ae Metric.isClosed_closedBall.measurableSet
      ((hrot_ae Q).mono fun y hy _ => hy)
  -- Step 4: Every g n x depends only on ‖x‖
  let e0 : E3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  have hg_radial : ∀ (n : ℕ) (x : E3), g n x = g n (‖x‖ • e0) := by
    intro n x
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu_norm : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
      obtain ⟨Q, hQ⟩ := exists_rot_map_unit he0_norm hu_norm
      have hQx : Q (‖x‖ • e0) = x := by
        rw [map_smul, hQ, smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
      conv_lhs => rw [← hQx]
      exact hg_rot n Q (‖x‖ • e0)
  -- Step 5: Define clamped radial k : ℝ → ℝ
  obtain ⟨C, hC_pos, hG_bdd⟩ := hbound
  let k_raw : ℝ → ℝ := fun t => limUnder atTop (fun n => g n (t • e0))
  let k : ℝ → ℝ := fun t =>
    if t ≤ 0 then 0
    else if t ≤ 1 then max 0 (min (C * t ^ (-(3 / 2 : ℝ))) (k_raw t))
    else max 0 (min (C / t) (k_raw t))
  have hk_pointwise : ∀ t : ℝ, 0 < t →
      0 ≤ k t ∧ (t ≤ 1 → k t ≤ C * t ^ (-(3 / 2 : ℝ))) ∧ (1 ≤ t → k t ≤ C / t) := by
    intro t ht
    have hnot : ¬ (t ≤ 0) := not_le.mpr ht
    dsimp [k]
    rw [if_neg hnot]
    by_cases ht1 : t ≤ 1
    · rw [if_pos ht1]
      refine ⟨le_max_left _ _, fun _ => ?_, fun hge => ?_⟩
      · exact max_le (by positivity) (min_le_left _ _)
      · have hteq : t = 1 := le_antisymm ht1 hge
        subst hteq
        simp only [Real.one_rpow, mul_one, div_one]
        exact max_le hC_pos.le (min_le_left _ _)
    · rw [if_neg ht1]
      refine ⟨le_max_left _ _, fun hle => absurd hle ht1, fun _ => ?_⟩
      exact max_le (by positivity) (min_le_left _ _)
  have hae_eq : ∀ᵐ x : E3 ∂volume, G_ν x = k ‖x‖ := by
    have hne0 : ∀ᵐ x : E3 ∂volume, x ≠ (0 : E3) := by
      rw [ae_iff]; simp
    filter_upwards [hg_tendsto, hG_bdd, hne0] with x htend ⟨hnn, hle1, hge1⟩ hx0
    have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have htend' : Tendsto (fun n => g n (‖x‖ • e0)) atTop (𝓝 (G_ν x)) := by
      simpa only [← hg_radial] using htend
    have hkraw : k_raw ‖x‖ = G_ν x := htend'.limUnder_eq
    dsimp [k]
    rw [if_neg (not_le.mpr hnx_pos), hkraw]
    by_cases h1 : ‖x‖ ≤ 1
    · rw [if_pos h1, min_eq_right (hle1 h1), max_eq_right hnn]
    · rw [if_neg h1, min_eq_right (hge1 (le_of_not_ge h1)), max_eq_right hnn]
  have hrep_k : RepresentsCovDensity ν (fun x => k ‖x‖) := by
    refine ⟨hrep.1.congr hae_eq, fun f h => ?_⟩
    rw [hrep.2 f h]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hsub_ae : ∀ᵐ y : E3 ∂volume, G_ν (x - y) = k ‖x - y‖ :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hae_eq
    refine integral_congr_ae ?_
    filter_upwards [hsub_ae] with y hy
    rw [hy]
  exact ⟨k, hrep_k, hae_eq, ⟨C, hC_pos, hk_pointwise⟩⟩

/-! ### 4. Transverse Gaussian `H_B(t)` convexity and monotonicity (Huang Lemma 5.4) -/

section TransverseGaussian
open scoped ContDiff

/-- A continuous midpoint-convex function on `(0, ∞)` is convex on `(0, ∞)`. -/
private lemma convexOn_Ioi_of_midpoint_continuous {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioi 0))
    (hmid : ∀ s u : ℝ, 0 < s → 0 < u → f ((s + u) / 2) ≤ (f s + f u) / 2) :
    ConvexOn ℝ (Ioi 0) f := by
  -- Step 1: Dyadic convexity by induction on n
  have hdyad : ∀ (n m : ℕ), m ≤ 2 ^ n → ∀ x y : ℝ, 0 < x → 0 < y →
      f ((1 - (m : ℝ) / (2 : ℝ) ^ n) * x + ((m : ℝ) / (2 : ℝ) ^ n) * y) ≤
        (1 - (m : ℝ) / (2 : ℝ) ^ n) * f x + ((m : ℝ) / (2 : ℝ) ^ n) * f y := by
    intro n
    induction n with
    | zero =>
      intro m hm x y _ _
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp
    | succ n ih =>
      intro m hm x y hx hy
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk : k ≤ 2 ^ n := by rw [pow_succ] at hm; omega
        have hfrac : ((k + k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (k : ℝ) / (2 : ℝ) ^ n := by
          push_cast; rw [pow_succ]; field_simp; ring
        rw [hfrac]
        exact ih k hk x y hx hy
      · have hk1 : k + 1 ≤ 2 ^ n := by rw [pow_succ] at hm; omega
        have hk0 : k ≤ 2 ^ n := by omega
        let t0 : ℝ := (k : ℝ) / (2 : ℝ) ^ n
        let t1 : ℝ := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        let p0 : ℝ := (1 - t0) * x + t0 * y
        let p1 : ℝ := (1 - t1) * x + t1 * y
        have ht0_le : t0 ≤ 1 := (div_le_one h2n).mpr (by exact_mod_cast hk0)
        have ht1_le : t1 ≤ 1 := (div_le_one h2n).mpr (by exact_mod_cast hk1)
        have ht0_nn : 0 ≤ t0 := by positivity
        have ht1_nn : 0 ≤ t1 := by positivity
        have hp0 : 0 < p0 := by
          rcases eq_or_lt_of_le ht0_nn with h0 | h0
          · dsimp [p0]; rw [← h0]; linarith
          · dsimp [p0]; nlinarith
        have hp1 : 0 < p1 := by
          dsimp [p1]; have : 0 < t1 := by dsimp [t1]; positivity
          nlinarith
        have hmid_pt : (1 - ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) * x +
            (((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) * y = (p0 + p1) / 2 := by
          dsimp [p0, p1, t0, t1]; push_cast; rw [pow_succ]; field_simp; ring
        have hmid_val : (1 - ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) * f x +
            (((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) * f y =
            ((1 - t0) * f x + t0 * f y + ((1 - t1) * f x + t1 * f y)) / 2 := by
          dsimp [t0, t1]; push_cast; rw [pow_succ]; field_simp; ring
        rw [hmid_pt, hmid_val]
        calc f ((p0 + p1) / 2)
            ≤ (f p0 + f p1) / 2 := hmid p0 p1 hp0 hp1
          _ ≤ ((1 - t0) * f x + t0 * f y + ((1 - t1) * f x + t1 * f y)) / 2 := by
              have h0 := ih k hk0 x y hx hy
              have h1 := ih (k + 1) hk1 x y hx hy
              linarith
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [mem_Ioi] at hx hy
  simp only [smul_eq_mul]
  let m : ℕ → ℕ := fun n => Nat.floor (b * (2 : ℝ) ^ n)
  let t : ℕ → ℝ := fun n => (m n : ℝ) / (2 : ℝ) ^ n
  have hm_le : ∀ n, m n ≤ 2 ^ n := fun n => by
    have h1 : b * (2 : ℝ) ^ n ≤ ((2 ^ n : ℕ) : ℝ) := by
      push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
    exact Nat.floor_le_of_le h1
  have ht_lim : Tendsto t atTop (𝓝 b) := by
    have hdist : ∀ n : ℕ, |t n - b| ≤ 1 / (2 : ℝ) ^ n := by
      intro n
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlo : (m n : ℝ) ≤ b * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
      have hhi : b * (2 : ℝ) ^ n < (m n : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [abs_le]
      dsimp [t]
      constructor
      · have h1 : b * (2 : ℝ) ^ n - 1 < (m n : ℝ) := by linarith
        have h2 : (b * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n ≤ (m n : ℝ) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right h1.le h2n.le
        rw [sub_div, mul_div_cancel_right₀ _ h2n.ne'] at h2
        linarith
      · rw [sub_le_iff_le_add]
        have : (m n : ℝ) / (2 : ℝ) ^ n ≤ b := (div_le_iff₀ h2n).mpr hlo
        linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n by positivity]
    refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm (fun n => by
      simpa [Real.norm_eq_abs] using hdist n) ?_)
    simpa [one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  have h1mt_lim : Tendsto (fun n => 1 - t n) atTop (𝓝 a) := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    exact tendsto_const_nhds.sub ht_lim
  have hpt_lim : Tendsto (fun n => (1 - t n) * x + t n * y) atTop (𝓝 (a * x + b * y)) :=
    (h1mt_lim.mul_const x).add (ht_lim.mul_const y)
  have hpt_pos : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have hlhs_lim : Tendsto (fun n => f ((1 - t n) * x + t n * y)) atTop (𝓝 (f (a * x + b * y))) :=
    (hcont.continuousAt (Ioi_mem_nhds hpt_pos)).tendsto.comp hpt_lim
  have hrhs_lim : Tendsto (fun n => (1 - t n) * f x + t n * f y) atTop (𝓝 (a * f x + b * f y)) :=
    (h1mt_lim.mul_const (f x)).add (ht_lim.mul_const (f y))
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
    (Eventually.of_forall fun n => hdyad n (m n) (hm_le n) x y hx hy)

/-- Monotonicity of finite differences for a convex function on `(0, ∞)`. -/
private lemma convexOn_diff_mono {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi 0) f)
    {t₁ t₂ h : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂) (hh : 0 < h) :
    f (t₁ + h) - f t₁ ≤ f (t₂ + h) - f t₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · have hslope_le : ∀ a b c : ℝ, 0 < a → a < b → b < c →
        (f b - f a) / (b - a) ≤ (f c - f b) / (c - b) := by
      intro a b c ha hab hbc
      have h1 := hf.secant_mono_aux1 (mem_Ioi.mpr ha) (mem_Ioi.mpr (by linarith)) hab hbc
      rw [div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)]
      nlinarith
    have hslope : (f (t₁ + h) - f t₁) / h ≤ (f (t₂ + h) - f t₂) / h := by
      rcases lt_trichotomy (t₁ + h) t₂ with hlt' | heq' | hgt'
      · have h1 := hslope_le t₁ (t₁ + h) t₂ ht₁ (by linarith) hlt'
        have h2 := hslope_le (t₁ + h) t₂ (t₂ + h) (by linarith) hlt' (by linarith)
        have hs1 : t₁ + h - t₁ = h := by ring
        have hs2 : t₂ + h - t₂ = h := by ring
        rw [hs1] at h1; rw [hs2] at h2
        exact h1.trans h2
      · have h1 := hslope_le t₁ t₂ (t₂ + h) ht₁ hlt (by linarith)
        rw [← heq'] at h1
        have hs1 : t₁ + h - t₁ = h := by ring
        have hs2 : t₁ + h + h - (t₁ + h) = h := by ring
        rw [hs1, hs2] at h1
        simpa [heq'] using h1
      · have h1 := hslope_le t₁ t₂ (t₁ + h) ht₁ hlt hgt'
        have h2 := hslope_le t₂ (t₁ + h) (t₂ + h) (by linarith) hgt' (by linarith)
        have hd1 : 0 < t₂ - t₁ := sub_pos.mpr hlt
        have hd2 : 0 < t₁ + h - t₂ := sub_pos.mpr hgt'
        have hd3 : 0 < t₂ + h - (t₁ + h) := by linarith
        have h1' : (f t₂ - f t₁) * (t₁ + h - t₂) ≤ (f (t₁ + h) - f t₂) * (t₂ - t₁) :=
          (div_le_div_iff₀ hd1 hd2).mp h1
        have h2' : (f (t₁ + h) - f t₂) * (t₂ + h - (t₁ + h)) ≤ (f (t₂ + h) - f (t₁ + h)) * (t₁ + h - t₂) :=
          (div_le_div_iff₀ hd2 hd3).mp h2
        have h1'' : (f (t₁ + h) - f t₁) / h ≤ (f (t₁ + h) - f t₂) / (t₁ + h - t₂) := by
          rw [div_le_div_iff₀ hh hd2]; nlinarith
        have h2'' : (f (t₁ + h) - f t₂) / (t₁ + h - t₂) ≤ (f (t₂ + h) - f t₂) / h := by
          rw [div_le_div_iff₀ hd2 hh]; nlinarith
        exact h1''.trans h2''
    exact (div_le_div_iff_of_pos_right hh).mp hslope

/-- 2D Gaussian autocorrelation: `∫_y e^{-2|y|²/B²} e^{-2|y - z|²/B²} dy = (B² π / 4) e^{-|z|²/B²}`. -/
private lemma gaussian_autocorr_2D {B : ℝ} (hB : 0 < B) (z : ℝ × ℝ) :
    ∫ y : ℝ × ℝ,
      Real.exp (-2 * (y.1 ^ 2 + y.2 ^ 2) / B ^ 2) *
      Real.exp (-2 * ((y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2) / B ^ 2) =
      (B ^ 2 * Real.pi / 4) * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2) := by
  have h1D : ∀ w : ℝ, ∫ x : ℝ,
      Real.exp (-2 * x ^ 2 / B ^ 2) * Real.exp (-2 * (x - w) ^ 2 / B ^ 2) =
      (B * Real.sqrt Real.pi / 2) * Real.exp (-(w ^ 2) / B ^ 2) := by
    intro w
    have hsplit : (fun x : ℝ => Real.exp (-2 * x ^ 2 / B ^ 2) * Real.exp (-2 * (x - w) ^ 2 / B ^ 2)) =
        fun x => Real.exp (-(w ^ 2) / B ^ 2) * Real.exp (-(4 / B ^ 2) * (x - w / 2) ^ 2) := by
      funext x
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; field_simp; ring
    rw [hsplit, integral_const_mul, integral_sub_right_eq_self
      (fun x : ℝ => Real.exp (-(4 / B ^ 2) * x ^ 2)) (w / 2), integral_gaussian (4 / B ^ 2)]
    have hsq : Real.sqrt (Real.pi / (4 / B ^ 2)) = B * Real.sqrt Real.pi / 2 := by
      rw [div_div_eq_mul_div, Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le,
        Real.sqrt_sq hB.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hsq]; ring
  have hfac : (fun y : ℝ × ℝ =>
      Real.exp (-2 * (y.1 ^ 2 + y.2 ^ 2) / B ^ 2) *
      Real.exp (-2 * ((y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2) / B ^ 2)) =
      fun y =>
        (Real.exp (-2 * y.1 ^ 2 / B ^ 2) * Real.exp (-2 * (y.1 - z.1) ^ 2 / B ^ 2)) *
        (Real.exp (-2 * y.2 ^ 2 / B ^ 2) * Real.exp (-2 * (y.2 - z.2) ^ 2 / B ^ 2)) := by
    funext y
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hfac, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  rw [integral_prod_mul (f := fun x : ℝ => Real.exp (-2 * x ^ 2 / B ^ 2) * Real.exp (-2 * (x - z.1) ^ 2 / B ^ 2))
    (g := fun y : ℝ => Real.exp (-2 * y ^ 2 / B ^ 2) * Real.exp (-2 * (y - z.2) ^ 2 / B ^ 2)),
    h1D z.1, h1D z.2]
  have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hexp : -(z.1 ^ 2) / B ^ 2 + -(z.2 ^ 2) / B ^ 2 = -(z.1 ^ 2 + z.2 ^ 2) / B ^ 2 := by ring
  calc B * Real.sqrt Real.pi / 2 * Real.exp (-(z.1 ^ 2) / B ^ 2) *
        (B * Real.sqrt Real.pi / 2 * Real.exp (-(z.2 ^ 2) / B ^ 2))
      = (B ^ 2 * (Real.sqrt Real.pi) ^ 2 / 4) *
        (Real.exp (-(z.1 ^ 2) / B ^ 2) * Real.exp (-(z.2 ^ 2) / B ^ 2)) := by ring
    _ = (B ^ 2 * Real.pi / 4) * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2) := by
        rw [hsq, ← Real.exp_add, hexp]

/-- Measure-preserving equivalence `E3 ≃ᵐ ℝ × (ℝ × ℝ)` splitting off coordinate 0. -/
private def e3SplitEquiv : E3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    { toFun := fun f => (f 0, (f 1, f 2))
      invFun := fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl
      measurable_toFun := (measurable_pi_apply 0).prodMk
        ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
      measurable_invFun := by
        rw [measurable_pi_iff]
        intro i
        fin_cases i
        · exact measurable_fst
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_snd }

private lemma e3SplitEquiv_measurePreserving :
    MeasurePreserving e3SplitEquiv (volume : Measure E3)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
      (volume : Measure E3) (volume : Measure (Fin 3 → ℝ)) :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have h2 : MeasurePreserving (fun f : Fin 3 → ℝ => (f 0, (f 1, f 2)))
      (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
    have hsplit := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have htail := MeasureTheory.volume_preserving_finTwoArrow ℝ
    have hcomp := (MeasurePreserving.id (volume : Measure ℝ) |>.prod htail).comp hsplit
    exact hcomp
  exact h2.comp h1

private lemma e3SplitEquiv_norm (x : E3) :
    ‖x‖ = Real.sqrt ((e3SplitEquiv x).1 ^ 2 + (e3SplitEquiv x).2.1 ^ 2 + (e3SplitEquiv x).2.2 ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rfl

private lemma comap_subtypeVal_null_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) (t : Set s) :
    (μ.comap Subtype.val) t = 0 ↔ μ (Subtype.val '' t) = 0 := by
  have hemb := MeasurableEmbedding.subtypeVal hs
  constructor
  · intro h0
    obtain ⟨u, htu, hum, hu0⟩ := exists_measurable_superset_of_null h0
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun v hv => hemb.measurableSet_image.mpr hv) μ hum] at hu0
    exact measure_mono_null (Set.image_mono htu) hu0
  · intro h0
    obtain ⟨u, htu, hum, hu0⟩ := exists_measurable_superset_of_null h0
    have hpre : t ⊆ Subtype.val ⁻¹' u := fun x hx => htu ⟨x, hx, rfl⟩
    refine measure_mono_null hpre ?_
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun v hv => hemb.measurableSet_image.mpr hv) μ (hum.preimage measurable_subtype_coe)]
    exact measure_mono_null (Set.image_preimage_subset _ _) hu0

/-- Transfer an a.e. property on `Ioi 0` to `E3` via `HaarToSphere.measurePreserving_homeomorphUnitSphereProd`. -/
private lemma ae_norm_of_ae_Ioi {P : ℝ → Prop}
    (hP : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), P t) :
    ∀ᵐ x : E3 ∂volume, P ‖x‖ := by
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hP_pow : ∀ᵐ t : Ioi (0 : ℝ) ∂(Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)), P t.1 := by
    rw [Measure.volumeIoiPow]
    have hcomap : ∀ᵐ t : Ioi (0 : ℝ) ∂((volume : Measure ℝ).comap Subtype.val), P t.1 := by
      rw [ae_iff] at hP ⊢
      rw [comap_subtypeVal_null_iff measurableSet_Ioi]
      rw [Measure.restrict_apply' measurableSet_Ioi] at hP
      refine measure_mono_null ?_ hP
      rintro _ ⟨⟨t, ht⟩, hnot, rfl⟩
      exact ⟨hnot, ht⟩
    exact (withDensity_absolutelyContinuous _ _).ae_le hcomap
  have hP_prod : ∀ᵐ p : Metric.sphere (0 : E3) 1 × Ioi (0 : ℝ)
      ∂((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))),
      P p.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae hP_pow
  have hP_compl : ∀ᵐ x : ({(0 : E3)}ᶜ : Set E3) ∂((volume : Measure E3).comap Subtype.val),
      P ‖x.1‖ := by
    have := hmp.quasiMeasurePreserving.ae hP_prod
    filter_upwards [this] with x hx
    simpa [homeomorphUnitSphereProd_apply_snd_coe] using hx
  rw [ae_iff] at hP_compl ⊢
  rw [comap_subtypeVal_null_iff (measurableSet_singleton (0 : E3)).compl] at hP_compl
  have h0 : (volume : Measure E3) {0} = 0 := by simp
  have hsub : {x : E3 | ¬ P ‖x‖} ⊆ ({0} : Set E3) ∪ (Subtype.val '' {x : ({(0 : E3)}ᶜ : Set E3) | ¬ P ‖x.1‖}) := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · exact Or.inr ⟨⟨x, hx0⟩, hx, rfl⟩
  exact measure_mono_null hsub (measure_union_null h0 hP_compl)

/-- Conversely, an a.e. radial property on `ball 0 1 ⊆ E3` transfers to `Ioo 0 1 ⊆ ℝ`. -/
private lemma ae_Ioo_of_ae_ball_norm {P : ℝ → Prop}
    (hP : ∀ᵐ x : E3 ∂(volume.restrict (Metric.ball (0 : E3) 1)), P ‖x‖) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)), P t := by
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hP_compl : ∀ᵐ x : ({(0 : E3)}ᶜ : Set E3) ∂((volume : Measure E3).comap Subtype.val),
      ‖x.1‖ < 1 → P ‖x.1‖ := by
    rw [ae_iff] at hP ⊢
    rw [comap_subtypeVal_null_iff (measurableSet_singleton (0 : E3)).compl]
    have hsub : Subtype.val '' {x : ({(0 : E3)}ᶜ : Set E3) | ¬ (‖x.1‖ < 1 → P ‖x.1‖)} ⊆
        {x : E3 | ¬ P ‖x‖} ∩ Metric.ball (0 : E3) 1 := by
      rintro _ ⟨⟨x, _⟩, hx, rfl⟩
      push Not at hx
      exact ⟨hx.2, by simpa [Metric.mem_ball] using hx.1⟩
    have hball0 : volume ({x : E3 | ¬ P ‖x‖} ∩ Metric.ball (0 : E3) 1) = 0 := by
      rwa [Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at hP
    exact measure_mono_null hsub hball0
  have hP_prod : ∀ᵐ p : Metric.sphere (0 : E3) 1 × Ioi (0 : ℝ)
      ∂((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))),
      p.2.1 < 1 → P p.2.1 := by
    have hsymm : MeasurePreserving (homeomorphUnitSphereProd E3).symm
        ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)))
        ((volume : Measure E3).comap Subtype.val) :=
      hmp.symm (homeomorphUnitSphereProd E3).toMeasurableEquiv
    have := hsymm.quasiMeasurePreserving.ae hP_compl
    filter_upwards [this] with p hp
    have hnorm : ‖((homeomorphUnitSphereProd E3).symm p).1‖ = p.2.1 := by
      simp [homeomorphUnitSphereProd_symm_apply_coe, norm_smul, abs_of_pos p.2.2, p.1.2]
    rwa [hnorm] at hp
  have hts_ne : (volume : Measure E3).toSphere univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    have hdim : Module.finrank ℝ E3 ≠ 0 := by simp
    have hball : (volume : Measure E3) (Metric.ball (0 : E3) 1) ≠ 0 :=
      (Metric.measure_ball_pos volume 0 one_pos).ne'
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hdim) hball
  rw [ae_iff] at hP_prod
  have hset_eq : {p : Metric.sphere (0 : E3) 1 × Ioi (0 : ℝ) | ¬ (p.2.1 < 1 → P p.2.1)} =
      (univ : Set (Metric.sphere (0 : E3) 1)) ×ˢ {t : Ioi (0 : ℝ) | ¬ (t.1 < 1 → P t.1)} := by
    ext p; simp
  rw [hset_eq, Measure.prod_prod] at hP_prod
  have hpow0 : (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))
      {t : Ioi (0 : ℝ) | ¬ (t.1 < 1 → P t.1)} = 0 :=
    (mul_eq_zero.mp hP_prod).resolve_left hts_ne
  have hcomap0 : ((volume : Measure ℝ).comap Subtype.val) {t : Ioi (0 : ℝ) | ¬ (t.1 < 1 → P t.1)} = 0 := by
    rw [Measure.volumeIoiPow] at hpow0
    obtain ⟨S, hsub, hSm, hS0⟩ := exists_measurable_superset_of_null hpow0
    rw [withDensity_apply _ hSm] at hS0
    have hae0 := (lintegral_eq_zero_iff (by fun_prop)).mp hS0
    have hfalse : ∀ᵐ t : Ioi (0 : ℝ) ∂(((volume : Measure ℝ).comap Subtype.val).restrict S), False := by
      filter_upwards [hae0] with t ht
      have hpos : (0 : ENNReal) < ENNReal.ofReal (t.1 ^ (Module.finrank ℝ E3 - 1)) :=
        ENNReal.ofReal_pos.mpr (pow_pos t.2 _)
      exact hpos.ne' ht
    rw [ae_iff] at hfalse
    have hS_null : ((volume : Measure ℝ).comap Subtype.val) S = 0 := by
      simpa [Measure.restrict_apply_univ] using hfalse
    exact measure_mono_null hsub hS_null
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
  rw [comap_subtypeVal_null_iff measurableSet_Ioi] at hcomap0
  refine measure_mono_null ?_ hcomap0
  rintro t ⟨hnotP, ht0, ht1⟩
  exact ⟨⟨t, ht0⟩, by push Not; exact ⟨ht1, hnotP⟩, rfl⟩

set_option maxHeartbeats 800000 in
/-- **Transverse Gaussian `H_B(t)` convexity and monotonicity** (the paper, §4, following
Huang Lemma 5.4): for a Euclidean-invariant, reflection-positive field law `ν` with radial
displacement density `k` satisfying `∫_{Q_1} k(|x|) dx = 1` and the local bounds,
`t ↦ t k(t)` has a nonincreasing version, whence `∫_{Q_{1/2}} k(|x|) dx ≥ 1/4`, with
equality forcing `k(t) = a₀ / t` a.e. on `(0, 1)` for some `a₀ > 0`. -/
theorem transverse_gaussian_monotonicity
    {ν : FieldLaw} {k : ℝ → ℝ}
    (hEucl : IsEuclideanInvariant ν)
    (hRP : IsReflectionPositive ν)
    (hmean : ∀ f : RealTest, fieldMean ν f = 0)
    (hrep : RepresentsCovDensity ν (fun x => k ‖x‖))
    (hnorm : ∫ x in cube 1, k ‖x‖ = 1)
    (hbound : ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ, 0 < t →
        0 ≤ k t ∧ (t ≤ 1 → k t ≤ C * t ^ (-(3 / 2 : ℝ))) ∧ (1 ≤ t → k t ≤ C / t)) :
    (1 / 4 : ℝ) ≤ ∫ x in cube (1 / 2), k ‖x‖ ∧
    (∫ x in cube (1 / 2), k ‖x‖ = 1 / 4 →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), k t = a₀ / t) := by
  obtain ⟨C, hC_pos, hk_bdd⟩ := hbound
  -- Step 1: Extract a genuinely Measurable radial version k' agreeing with k a.e. on Ioi 0
  have hex_k_meas : ∃ k' : ℝ → ℝ,
      Measurable k' ∧
      (∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), k' t = k t) ∧
      (∀ t : ℝ, 0 < t →
        0 ≤ k' t ∧ (t ≤ 1 → k' t ≤ C * t ^ (-(3 / 2 : ℝ))) ∧ (1 ≤ t → k' t ≤ C / t)) := by
    have hloc : AEStronglyMeasurable (fun x : E3 => k ‖x‖) volume := hrep.1.aestronglyMeasurable
    have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
    have hcomp : AEStronglyMeasurable (fun p : Metric.sphere (0 : E3) 1 × Ioi (0 : ℝ) => k p.2.1)
        ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
      have h1 : AEStronglyMeasurable (fun x : ({(0 : E3)}ᶜ : Set E3) => k ‖x.1‖)
          ((volume : Measure E3).comap Subtype.val) := by
        have hqmp : QuasiMeasurePreserving (Subtype.val : ({(0 : E3)}ᶜ : Set E3) → E3)
            ((volume : Measure E3).comap Subtype.val) volume := by
          refine ⟨measurable_subtypeVal.aemeasurable, Measure.AbsolutelyContinuous.mk fun S hSm hS0 => ?_⟩
          rw [Measure.map_apply measurable_subtypeVal hSm,
            comap_subtypeVal_null_iff (measurableSet_singleton (0 : E3)).compl]
          exact measure_mono_null (Set.image_preimage_subset _ _) hS0
        exact hloc.comp_quasiMeasurePreserving hqmp
      have hsymm : MeasurePreserving (homeomorphUnitSphereProd E3).symm
          ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)))
          ((volume : Measure E3).comap Subtype.val) :=
        hmp.symm (homeomorphUnitSphereProd E3).toMeasurableEquiv
      have h2 := h1.comp_measurePreserving hsymm
      refine h2.congr (Eventually.of_forall fun p => ?_)
      simp [homeomorphUnitSphereProd_symm_apply_coe, norm_smul, abs_of_pos p.2.2, p.1.2]
    let g := hcomp.mk (fun p : Metric.sphere (0 : E3) 1 × Ioi (0 : ℝ) => k p.2.1)
    have hg_sm : StronglyMeasurable g := hcomp.stronglyMeasurable_mk
    have hg_ae : (fun p : Metric.sphere (0 : E3) 1 × Ioi (0 : ℝ) => k p.2.1) =ᵐ[
        (volume : Measure E3).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))] g :=
      hcomp.ae_eq_mk
    have hae_slice : ∀ᵐ u : Metric.sphere (0 : E3) 1 ∂(volume : Measure E3).toSphere,
        ∀ᵐ t : Ioi (0 : ℝ) ∂(Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)), k t.1 = g (u, t) :=
      Measure.ae_ae_of_ae_prod hg_ae
    have hts_ne : (volume : Measure E3).toSphere ≠ 0 := Measure.toSphere_ne_zero (volume : Measure E3)
    have hex_u : ∃ u : Metric.sphere (0 : E3) 1,
        ∀ᵐ t : Ioi (0 : ℝ) ∂(Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)), k t.1 = g (u, t) := by
      by_contra hnone
      rw [not_exists] at hnone
      rw [ae_iff] at hae_slice
      have hall : {u : Metric.sphere (0 : E3) 1 |
          ¬ ∀ᵐ t : Ioi (0 : ℝ) ∂(Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)), k t.1 = g (u, t)} = univ := by
        ext u; simp only [mem_setOf_eq, mem_univ, iff_true]; exact hnone u
      rw [hall] at hae_slice
      exact hts_ne (Measure.measure_univ_eq_zero.mp hae_slice)
    obtain ⟨u, hu⟩ := hex_u
    have hac_comap : ((volume : Measure ℝ).comap Subtype.val) ≪
        Measure.volumeIoiPow (Module.finrank ℝ E3 - 1) := by
      refine Measure.AbsolutelyContinuous.mk fun S hSm hS0 => ?_
      rw [Measure.volumeIoiPow, withDensity_apply _ hSm] at hS0
      have hae0 := (lintegral_eq_zero_iff (by fun_prop)).mp hS0
      have hfalse : ∀ᵐ t : Ioi (0 : ℝ) ∂(((volume : Measure ℝ).comap Subtype.val).restrict S), False := by
        filter_upwards [hae0] with t ht
        have hpos : (0 : ENNReal) < ENNReal.ofReal (t.1 ^ (Module.finrank ℝ E3 - 1)) :=
          ENNReal.ofReal_pos.mpr (pow_pos t.2 _)
        exact hpos.ne' ht
      rw [ae_iff] at hfalse
      simpa [Measure.restrict_apply_univ] using hfalse
    have hu_comap : ∀ᵐ t : Ioi (0 : ℝ) ∂((volume : Measure ℝ).comap Subtype.val), k t.1 = g (u, t) :=
      hac_comap.ae_le hu
    let k_raw : ℝ → ℝ := fun t => if ht : 0 < t then g (u, ⟨t, ht⟩) else 0
    have hk_raw_meas : Measurable k_raw := by
      have hsm_sub : StronglyMeasurable (fun t : Ioi (0 : ℝ) => g (u, t)) :=
        hg_sm.comp_measurable (measurable_const.prodMk measurable_id)
      intro s hs
      have h1 : MeasurableSet (Subtype.val '' ((fun t : Ioi (0 : ℝ) => g (u, t)) ⁻¹' s)) :=
        (MeasurableEmbedding.subtypeVal measurableSet_Ioi).measurableSet_image.mpr
          (hsm_sub.measurable hs)
      by_cases h0 : (0 : ℝ) ∈ s
      · have heq : k_raw ⁻¹' s =
            (Subtype.val '' ((fun t : Ioi (0 : ℝ) => g (u, t)) ⁻¹' s)) ∪ (Ioi (0 : ℝ))ᶜ := by
          ext t; by_cases ht : 0 < t
          · simp only [mem_preimage, k_raw, dif_pos ht, mem_union, mem_image, Subtype.exists,
              exists_and_right, exists_eq_right, mem_compl_iff, mem_Ioi, not_lt]
            exact ⟨fun h => Or.inl ⟨ht, h⟩, fun h => h.elim (fun ⟨_, hh⟩ => hh) (fun hle => absurd ht (not_lt.mpr hle))⟩
          · simp only [mem_preimage, k_raw, dif_neg ht, mem_union, mem_compl_iff, mem_Ioi]
            exact ⟨fun _ => Or.inr ht, fun _ => h0⟩
        rw [heq]; exact h1.union measurableSet_Ioi.compl
      · have heq : k_raw ⁻¹' s = Subtype.val '' ((fun t : Ioi (0 : ℝ) => g (u, t)) ⁻¹' s) := by
          ext t; by_cases ht : 0 < t
          · simp only [mem_preimage, k_raw, dif_pos ht, mem_image, Subtype.exists, exists_and_right,
              exists_eq_right, mem_Ioi]
            exact ⟨fun h => ⟨ht, h⟩, fun ⟨_, h⟩ => h⟩
          · simp only [mem_preimage, k_raw, dif_neg ht, mem_image, Subtype.exists, exists_and_right,
              exists_eq_right, mem_Ioi]
            exact ⟨fun h => absurd h h0, fun ⟨hpos, _⟩ => absurd hpos ht⟩
        rw [heq]; exact h1
    have hk_raw_ae : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), k_raw t = k t := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
      rw [ae_iff, comap_subtypeVal_null_iff measurableSet_Ioi] at hu_comap
      refine measure_mono_null ?_ hu_comap
      rintro t ⟨hne, ht⟩
      refine ⟨⟨t, ht⟩, ?_, rfl⟩
      intro heq
      have hk_eq : k_raw t = g (u, ⟨t, ht⟩) := dif_pos ht
      exact hne (hk_eq.trans heq.symm)
    let k' : ℝ → ℝ := fun t =>
      if t ≤ 0 then 0
      else if t ≤ 1 then max 0 (min (C * t ^ (-(3 / 2 : ℝ))) (k_raw t))
      else max 0 (min (C / t) (k_raw t))
    have hk'_meas : Measurable k' := by
      refine Measurable.ite measurableSet_Iic measurable_const ?_
      refine Measurable.ite measurableSet_Iic ?_ ?_
      · exact measurable_const.max ((measurable_const.mul (measurable_id.pow_const _)).min hk_raw_meas)
      · exact measurable_const.max ((measurable_const.div measurable_id).min hk_raw_meas)
    have hk'_bdd : ∀ t : ℝ, 0 < t →
        0 ≤ k' t ∧ (t ≤ 1 → k' t ≤ C * t ^ (-(3 / 2 : ℝ))) ∧ (1 ≤ t → k' t ≤ C / t) := by
      intro t ht
      dsimp [k']; rw [if_neg (not_le.mpr ht)]
      by_cases ht1 : t ≤ 1
      · rw [if_pos ht1]
        refine ⟨le_max_left _ _, fun _ => max_le (by positivity) (min_le_left _ _), fun hge => ?_⟩
        have hteq : t = 1 := le_antisymm ht1 hge
        subst hteq; simp only [Real.one_rpow, mul_one, div_one]
        exact max_le hC_pos.le (min_le_left _ _)
      · rw [if_neg ht1]
        exact ⟨le_max_left _ _, fun hle => absurd hle ht1, fun _ => max_le (by positivity) (min_le_left _ _)⟩
    have hk'_ae : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), k' t = k t := by
      filter_upwards [hk_raw_ae, ae_restrict_mem measurableSet_Ioi] with t hraw ht
      obtain ⟨hnn, hle1, hge1⟩ := hk_bdd t ht
      dsimp [k']; rw [if_neg (not_le.mpr ht), hraw]
      by_cases ht1 : t ≤ 1
      · rw [if_pos ht1, min_eq_right (hle1 ht1), max_eq_right hnn]
      · rw [if_neg ht1, min_eq_right (hge1 (le_of_not_ge ht1)), max_eq_right hnn]
    exact ⟨k', hk'_meas, hk'_ae, hk'_bdd⟩
  obtain ⟨k', hk'_meas, hk'_ae, hk'_bdd⟩ := hex_k_meas
  have hk'_E3_ae : ∀ᵐ x : E3 ∂volume, k' ‖x‖ = k ‖x‖ := ae_norm_of_ae_Ioi hk'_ae
  have hrep' : RepresentsCovDensity ν (fun x => k' ‖x‖) := by
    refine ⟨hrep.1.congr (hk'_E3_ae.mono fun _ h => h.symm), fun f h => ?_⟩
    rw [hrep.2 f h]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hsub_ae : ∀ᵐ y : E3 ∂volume, k' ‖x - y‖ = k ‖x - y‖ :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hk'_E3_ae
    exact integral_congr_ae (hsub_ae.mono fun y hy => by dsimp only; rw [hy])
  have hnorm' : ∫ x in cube 1, k' ‖x‖ = 1 :=
    (setIntegral_congr_ae (cube_measurableSet 1) (hk'_E3_ae.mono fun _ hx _ => hx)).trans hnorm
  have hhalf_eq_k : ∫ x in cube (1 / 2), k' ‖x‖ = ∫ x in cube (1 / 2), k ‖x‖ :=
    setIntegral_congr_ae (cube_measurableSet (1 / 2)) (hk'_E3_ae.mono fun _ hx _ => hx)
  suffices hgoal : (1 / 4 : ℝ) ≤ ∫ x in cube (1 / 2), k' ‖x‖ ∧
      (∫ x in cube (1 / 2), k' ‖x‖ = 1 / 4 →
        ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), k' t = a₀ / t) by
    refine ⟨hhalf_eq_k ▸ hgoal.1, fun heq => ?_⟩
    obtain ⟨a₀, ha₀, hae'⟩ := hgoal.2 (hhalf_eq_k.trans heq)
    have hk'_Ioo : ∀ᵐ t : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)), k' t = k t :=
      ae_mono (Measure.restrict_mono (fun _ (h : _ ∈ Ioo (0 : ℝ) 1) => h.1) le_rfl) hk'_ae
    exact ⟨a₀, ha₀, (hk'_Ioo.and hae').mono fun _ ⟨h1, h2⟩ => h1.symm.trans h2⟩
  clear hrep hnorm hk_bdd hk'_ae hk'_E3_ae hhalf_eq_k
  -- Work with k := k' (measurable!)
  let k := k'
  have hk_meas : Measurable k := hk'_meas
  have hk_aemeas_Ioi : AEStronglyMeasurable k (volume.restrict (Ioi (0 : ℝ))) :=
    hk_meas.aestronglyMeasurable
  have hk_bdd := hk'_bdd
  have hrep := hrep'
  have hnorm := hnorm'
  -- Step 2: Uniform bound u * k u ≤ C * max 1 (u^(-1/2)) on Ioi 0
  have huk_bdd : ∀ u : ℝ, 0 < u → 0 ≤ u * k u ∧ u * k u ≤ C * max 1 (u ^ (-(1 / 2 : ℝ))) := by
    intro u hu
    obtain ⟨hnn, hle1, hge1⟩ := hk_bdd u hu
    refine ⟨mul_nonneg hu.le hnn, ?_⟩
    by_cases hu1 : u ≤ 1
    · have h1 := hle1 hu1
      have hpow : u * u ^ (-(3 / 2 : ℝ)) = u ^ (-(1 / 2 : ℝ)) := by
        calc u * u ^ (-(3 / 2 : ℝ)) = u ^ (1 : ℝ) * u ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = u ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add hu _ _).symm
          _ = u ^ (-(1 / 2 : ℝ)) := by norm_num
      calc u * k u ≤ u * (C * u ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left h1 hu.le
        _ = C * (u * u ^ (-(3 / 2 : ℝ))) := by ring
        _ = C * u ^ (-(1 / 2 : ℝ)) := by rw [hpow]
        _ ≤ C * max 1 (u ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le
    · have h1 := hge1 (le_of_not_ge hu1)
      calc u * k u ≤ u * (C / u) := mul_le_mul_of_nonneg_left h1 hu.le
        _ = C := by field_simp
        _ = C * 1 := by ring
        _ ≤ C * max 1 (u ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (le_max_left _ _) hC_pos.le
  -- Step 3: Define H B t for B ≥ 1, t > 0
  let H : ℝ → ℝ → ℝ := fun B t =>
    2 * Real.pi * Real.exp (t ^ 2 / B ^ 2) *
      ∫ u in Ioi t, u * Real.exp (-(u ^ 2) / B ^ 2) * k u
  -- Integrability of u ↦ u * exp(-u²/B²) * k u on Ioi t for any t > 0, B ≥ 1
  have hint_H : ∀ B t : ℝ, 1 ≤ B → 0 < t →
      IntegrableOn (fun u : ℝ => u * Real.exp (-(u ^ 2) / B ^ 2) * k u) (Ioi t) volume := by
    intro B t hB ht
    have hBpos : 0 < B := by linarith
    have hdom_int : IntegrableOn
        (fun u : ℝ => C * max 1 (t ^ (-(1 / 2 : ℝ))) * Real.exp (-(u ^ 2) / B ^ 2)) (Ioi t) volume := by
      have hg : Integrable (fun u : ℝ => Real.exp (-(1 / B ^ 2) * u ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by positivity)
      refine (hg.const_mul (C * max 1 (t ^ (-(1 / 2 : ℝ))))).integrableOn.congr_fun (fun u _ => ?_)
        measurableSet_Ioi
      congr 2; ring
    refine hdom_int.mono' ?_ ?_
    · have hmeas_k : AEStronglyMeasurable k (volume.restrict (Ioi t)) :=
        hk_aemeas_Ioi.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi ht.le) le_rfl)
      exact ((continuous_id.mul (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable.mul
        hmeas_k)
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
      have hu_pos : 0 < u := lt_trans ht hu
      have h1 := huk_bdd u hu_pos
      have hpow_le : u ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ht (le_of_lt hu) (by norm_num)
      have hmax_le : max 1 (u ^ (-(1 / 2 : ℝ))) ≤ max 1 (t ^ (-(1 / 2 : ℝ))) :=
        max_le_max_left 1 hpow_le
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hu_pos.le (Real.exp_pos _).le) (hk_bdd u hu_pos).1)]
      calc u * Real.exp (-(u ^ 2) / B ^ 2) * k u
          = (u * k u) * Real.exp (-(u ^ 2) / B ^ 2) := by ring
        _ ≤ (C * max 1 (u ^ (-(1 / 2 : ℝ)))) * Real.exp (-(u ^ 2) / B ^ 2) :=
            mul_le_mul_of_nonneg_right h1.2 (Real.exp_pos _).le
        _ ≤ (C * max 1 (t ^ (-(1 / 2 : ℝ)))) * Real.exp (-(u ^ 2) / B ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le hC_pos.le) (Real.exp_pos _).le
  -- Continuity of H B on Ioi 0
  have hH_cont : ∀ B : ℝ, 1 ≤ B → ContinuousOn (H B) (Ioi 0) := by
    intro B hB
    intro t₀ ht₀
    have ht₀_pos : 0 < t₀ := mem_Ioi.mp ht₀
    refine ContinuousAt.continuousWithinAt ?_
    dsimp [H]
    refine (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      ((continuousAt_id.pow 2).div_const (B ^ 2)))).mul ?_
    -- Continuity of t ↦ ∫ u in Ioi t, f u at t₀ > 0
    let f : ℝ → ℝ := fun u => u * Real.exp (-(u ^ 2) / B ^ 2) * k u
    have hf_int : IntegrableOn f (Ioi (t₀ / 3)) volume := hint_H B (t₀ / 3) hB (by linarith)
    have hdiff : ∀ᶠ t in 𝓝 t₀,
        (∫ u in Ioi t, f u) = (∫ u in Ioi (t₀ / 2), f u) - ∫ u in (t₀ / 2)..t, f u := by
      filter_upwards [Ioi_mem_nhds (by linarith : t₀ / 2 < t₀)] with t ht
      have ht_le : t₀ / 2 ≤ t := le_of_lt ht
      have hdisj : Disjoint (Ioc (t₀ / 2) t) (Ioi t) :=
        Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 h2
      have hunion : Ioc (t₀ / 2) t ∪ Ioi t = Ioi (t₀ / 2) := Ioc_union_Ioi_eq_Ioi ht_le
      have hf_int2 : IntegrableOn f (Ioi (t₀ / 2)) volume :=
        hf_int.mono_set (Ioi_subset_Ioi (by linarith))
      have hsplit := setIntegral_union hdisj measurableSet_Ioi
        (hf_int2.mono_set Ioc_subset_Ioi_self) (hf_int2.mono_set (Ioi_subset_Ioi ht_le))
      rw [hunion] at hsplit
      rw [intervalIntegral.integral_of_le ht_le]
      linarith
    have hcont_int : ContinuousAt (fun t => (∫ u in Ioi (t₀ / 2), f u) - ∫ u in (t₀ / 2)..t, f u) t₀ := by
      refine continuousAt_const.sub ?_
      have hint_ivl : IntegrableOn f (uIcc (t₀ / 2) (t₀ + 1)) volume := by
        rw [uIcc_of_le (by linarith)]
        exact hf_int.mono_set fun x hx => lt_of_lt_of_le (by linarith) hx.1
      have hcont_on : ContinuousOn (fun t => ∫ u in (t₀ / 2)..t, f u) (Icc (t₀ / 2) (t₀ + 1)) := by
        have h := intervalIntegral.continuousOn_primitive_interval hint_ivl
        rwa [uIcc_of_le (by linarith)] at h
      exact hcont_on.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    exact hcont_int.congr (hdiff.mono fun t ht => ht.symm)
  -- Step 4: 2D polar formula for H B t
  have hH_polar : ∀ B t : ℝ, 1 ≤ B → 0 < t →
      H B t = ∫ y : ℝ × ℝ,
        Real.exp (-(y.1 ^ 2 + y.2 ^ 2) / B ^ 2) * k (Real.sqrt (t ^ 2 + y.1 ^ 2 + y.2 ^ 2)) := by
    intro B t hB ht
    let g2 : ℝ × ℝ → ℝ := fun y =>
      Real.exp (-(y.1 ^ 2 + y.2 ^ 2) / B ^ 2) * k (Real.sqrt (t ^ 2 + y.1 ^ 2 + y.2 ^ 2))
    rw [← integral_comp_polarCoord_symm g2]
    have hpol : ∀ p : ℝ × ℝ, p ∈ polarCoord.target →
        p.1 • g2 (polarCoord.symm p) =
          p.1 * Real.exp (-(p.1 ^ 2) / B ^ 2) * k (Real.sqrt (t ^ 2 + p.1 ^ 2)) := by
      intro p _
      dsimp [g2, polarCoord]
      have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        have := Real.cos_sq_add_sin_sq p.2
        calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 := by rw [this, mul_one]
      rw [add_assoc, hsq, mul_assoc]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpol]
    have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
    rw [htarget, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
    have hmul_one : (fun p : ℝ × ℝ => p.1 * Real.exp (-(p.1 ^ 2) / B ^ 2) * k (Real.sqrt (t ^ 2 + p.1 ^ 2))) =
        fun p => (p.1 * Real.exp (-(p.1 ^ 2) / B ^ 2) * k (Real.sqrt (t ^ 2 + p.1 ^ 2))) * (1 : ℝ) := by
      funext p; rw [mul_one]
    have hpi_nn : (0 : ℝ) ≤ Real.pi - -Real.pi := by linarith [Real.pi_pos]
    have hvol_pi : ∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal hpi_nn]
      ring
    rw [hmul_one, setIntegral_prod_mul (f := fun r : ℝ =>
        r * Real.exp (-(r ^ 2) / B ^ 2) * k (Real.sqrt (t ^ 2 + r ^ 2))) (g := fun _ : ℝ => (1 : ℝ)),
      hvol_pi]
    -- Substitute u = √(t² + r²) on Ioi 0
    let φ : ℝ → ℝ := fun r => Real.sqrt (t ^ 2 + r ^ 2)
    let φ' : ℝ → ℝ := fun r => r / Real.sqrt (t ^ 2 + r ^ 2)
    have hφ_img : φ '' Ioi (0 : ℝ) = Ioi t := by
      ext u; constructor
      · rintro ⟨r, hr, rfl⟩
        have hpos : t ^ 2 < t ^ 2 + r ^ 2 := by nlinarith [mem_Ioi.mp hr]
        exact (Real.lt_sqrt ht.le).mpr hpos
      · intro hu
        have hu_gt : t < u := mem_Ioi.mp hu
        refine ⟨Real.sqrt (u ^ 2 - t ^ 2), Real.sqrt_pos.mpr (by nlinarith), ?_⟩
        dsimp [φ]
        rw [Real.sq_sqrt (by nlinarith : 0 ≤ u ^ 2 - t ^ 2), add_sub_cancel,
          Real.sqrt_sq (by linarith)]
    have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := by
      intro r₁ hr₁ r₂ hr₂ h
      have hsq : t ^ 2 + r₁ ^ 2 = t ^ 2 + r₂ ^ 2 := by
        have := congr_arg (fun z => z ^ 2) h
        simpa [φ, Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + r₁ ^ 2),
          Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + r₂ ^ 2)] using this
      nlinarith [mem_Ioi.mp hr₁, mem_Ioi.mp hr₂]
    have hφ_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' r) (Ioi (0 : ℝ)) r := by
      intro r hr
      have hpos : 0 < t ^ 2 + r ^ 2 := by positivity
      have h1 : HasDerivAt (fun s : ℝ => t ^ 2 + s ^ 2) (2 * r) r := by
        simpa [Pi.add_def] using (hasDerivAt_const r (t ^ 2)).add (hasDerivAt_pow 2 r)
      have h2 := (h1.sqrt hpos.ne').hasDerivWithinAt (s := Ioi (0 : ℝ))
      refine h2.congr_deriv ?_
      dsimp [φ']; field_simp
    have hsubst := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hφ_deriv hφ_inj (fun u => u * Real.exp (-(u ^ 2) / B ^ 2) * k u)
    rw [hφ_img] at hsubst
    dsimp [H]
    rw [hsubst]
    have hcongr : ∫ r in Ioi (0 : ℝ), |φ' r| • (φ r * Real.exp (-(φ r ^ 2) / B ^ 2) * k (φ r)) =
        Real.exp (-(t ^ 2) / B ^ 2) *
          ∫ r in Ioi (0 : ℝ), r * Real.exp (-(r ^ 2) / B ^ 2) * k (Real.sqrt (t ^ 2 + r ^ 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr_pos : 0 < r := mem_Ioi.mp hr
      have hsq_pos : 0 < Real.sqrt (t ^ 2 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have habs : |φ' r| = r / Real.sqrt (t ^ 2 + r ^ 2) := abs_of_pos (div_pos hr_pos hsq_pos)
      rw [smul_eq_mul, habs]
      dsimp [φ]
      rw [Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + r ^ 2),
        show -(t ^ 2 + r ^ 2) / B ^ 2 = -(t ^ 2) / B ^ 2 + -(r ^ 2) / B ^ 2 by ring,
        Real.exp_add]
      field_simp [hsq_pos.ne']
    rw [hcongr]
    have hexp_cancel : Real.exp (t ^ 2 / B ^ 2) * Real.exp (-(t ^ 2) / B ^ 2) = 1 := by
      rw [← Real.exp_add]; have : t ^ 2 / B ^ 2 + -(t ^ 2) / B ^ 2 = 0 := by ring
      rw [this, Real.exp_zero]
    calc 2 * Real.pi * Real.exp (t ^ 2 / B ^ 2) *
          (Real.exp (-(t ^ 2) / B ^ 2) *
            ∫ r in Ioi (0 : ℝ), r * Real.exp (-(r ^ 2) / B ^ 2) * k (Real.sqrt (t ^ 2 + r ^ 2)))
        = 2 * Real.pi * (Real.exp (t ^ 2 / B ^ 2) * Real.exp (-(t ^ 2) / B ^ 2)) *
            ∫ r in Ioi (0 : ℝ), r * Real.exp (-(r ^ 2) / B ^ 2) * k (Real.sqrt (t ^ 2 + r ^ 2)) := by ring
      _ = (∫ r in Ioi (0 : ℝ), r * Real.exp (-(r ^ 2) / B ^ 2) * k (Real.sqrt (t ^ 2 + r ^ 2))) *
            (2 * Real.pi) := by rw [hexp_cancel, mul_one]; ring
  -- Step 5: Midpoint convexity of H B on Ioi 0 from reflection positivity hRP
  have hH_mid : ∀ B : ℝ, 1 ≤ B → ∀ s u : ℝ, 0 < s → 0 < u →
      H B ((s + u) / 2) ≤ (H B s + H B u) / 2 := by
    intro B hB s u hs hu
    have hBpos : 0 < B := by linarith
    let t₀ : ℝ := s / 2
    let t₁ : ℝ := u / 2
    have ht₀ : 0 < t₀ := by positivity
    have ht₁ : 0 < t₁ := by positivity
    let e0 : E3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
    have he0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
    -- Smooth 1D normalized bumps ρ n centered at 0 of radius 1 / (n + N0)
    obtain ⟨N0, hN0⟩ := exists_nat_gt (4 / min t₀ t₁)
    have hrad_lt : ∀ n : ℕ, 1 / ((n + N0 : ℕ) : ℝ) < min t₀ t₁ / 4 := by
      intro n
      have hmin_pos : 0 < min t₀ t₁ := lt_min ht₀ ht₁
      have hgt : 4 / min t₀ t₁ < ((n + N0 : ℕ) : ℝ) := by
        push_cast; linarith
      have hden_pos : (0 : ℝ) < ((n + N0 : ℕ) : ℝ) := lt_trans (by positivity) hgt
      rw [div_lt_iff₀ hden_pos, div_mul_eq_mul_div, one_lt_div (by norm_num : (0 : ℝ) < 4)]
      have h1 := (div_lt_iff₀ hmin_pos).mp hgt
      linarith
    let bump1D (n : ℕ) : ContDiffBump (0 : ℝ) :=
      { rIn := 1 / (2 * ((n + N0 : ℕ) : ℝ))
        rOut := 1 / ((n + N0 : ℕ) : ℝ)
        rIn_pos := by
          have : 0 < 4 / min t₀ t₁ := div_pos (by norm_num) (lt_min ht₀ ht₁)
          have : (0 : ℝ) < ((n + N0 : ℕ) : ℝ) := by push_cast; linarith
          positivity
        rIn_lt_rOut := by
          have : 0 < 4 / min t₀ t₁ := div_pos (by norm_num) (lt_min ht₀ ht₁)
          have hpos : (0 : ℝ) < ((n + N0 : ℕ) : ℝ) := by push_cast; linarith
          rw [div_lt_div_iff₀ (by positivity) hpos]; linarith }
    let ρ (n : ℕ) (x : ℝ) : ℝ := (bump1D n).normed volume x
    have hρ_smooth : ∀ n, ContDiff ℝ ∞ (ρ n) := fun n => (bump1D n).contDiff_normed
    have hρ_nn : ∀ n x, 0 ≤ ρ n x := fun n x => (bump1D n).nonneg_normed x
    have hρ_int : ∀ n, ∫ x : ℝ, ρ n x = 1 := fun n => (bump1D n).integral_normed
    have hρ_supp : ∀ n, tsupport (ρ n) ⊆ Metric.closedBall (0 : ℝ) (1 / ((n + N0 : ℕ) : ℝ)) := by
      intro n
      have hsub : Function.support (ρ n) ⊆ Metric.ball (0 : ℝ) (1 / ((n + N0 : ℕ) : ℝ)) := by
        dsimp [ρ]; rw [(bump1D n).support_normed_eq]
      exact (closure_mono hsub).trans (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
    -- Smooth 1D cutoffs chi1D M on ℝ -> 2D tensor cutoff χ M y = chi1D M y.1 * chi1D M y.2
    let chi1D (M : ℕ) : ContDiffBump (0 : ℝ) :=
      { rIn := (M : ℝ) + 1
        rOut := (M : ℝ) + 2
        rIn_pos := by positivity
        rIn_lt_rOut := by linarith }
    let chi2D (M : ℕ) (y : ℝ × ℝ) : ℝ := (chi1D M) y.1 * (chi1D M) y.2
    have hchi2D_cont : ∀ M : ℕ, Continuous (chi2D M) := fun M =>
      ((chi1D M).continuous.comp continuous_fst).mul ((chi1D M).continuous.comp continuous_snd)
    have hchi2D_smooth : ∀ M : ℕ, ContDiff ℝ ∞ (chi2D M) := fun M =>
      ((chi1D M).contDiff.comp contDiff_fst).mul ((chi1D M).contDiff.comp contDiff_snd)
    have hchi2D_nn : ∀ (M : ℕ) (y : ℝ × ℝ), 0 ≤ chi2D M y := fun M y =>
      mul_nonneg ((chi1D M).nonneg' y.1) ((chi1D M).nonneg' y.2)
    have hchi2D_le1 : ∀ (M : ℕ) (y : ℝ × ℝ), chi2D M y ≤ 1 := fun M y => by
      dsimp [chi2D]
      calc (chi1D M) y.1 * (chi1D M) y.2 ≤ 1 * 1 :=
            mul_le_mul (chi1D M).le_one (chi1D M).le_one ((chi1D M).nonneg' _) zero_le_one
        _ = 1 := one_mul 1
    have hchi2D_supp : ∀ (M : ℕ) (y : ℝ × ℝ), chi2D M y ≠ 0 → |y.1| < (M : ℝ) + 2 ∧ |y.2| < (M : ℝ) + 2 := by
      intro M y hne
      have h1 : (chi1D M) y.1 ≠ 0 := fun h => hne (by simp [chi2D, h])
      have h2 : (chi1D M) y.2 ≠ 0 := fun h => hne (by simp [chi2D, h])
      have hm1 : y.1 ∈ Metric.ball (0 : ℝ) ((M : ℝ) + 2) := (chi1D M).support_eq ▸ Function.mem_support.mpr h1
      have hm2 : y.2 ∈ Metric.ball (0 : ℝ) ((M : ℝ) + 2) := (chi1D M).support_eq ▸ Function.mem_support.mpr h2
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hm1 hm2
      exact ⟨hm1, hm2⟩
    have hchi2D_one : ∀ (M : ℕ) (y : ℝ × ℝ), |y.1| ≤ (M : ℝ) + 1 → |y.2| ≤ (M : ℝ) + 1 → chi2D M y = 1 := by
      intro M y h1 h2
      have ho1 : (chi1D M) y.1 = 1 :=
        (chi1D M).one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right, chi1D] using h1)
      have ho2 : (chi1D M) y.2 = 1 :=
        (chi1D M).one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right, chi1D] using h2)
      simp [chi2D, ho1, ho2]
    let gB (y : ℝ × ℝ) : ℝ := Real.exp (-2 * (y.1 ^ 2 + y.2 ^ 2) / B ^ 2)
    let ψ (M : ℕ) (y : ℝ × ℝ) : ℝ := chi2D M y * gB y
    have hf_mk : ∀ (n M : ℕ) (t : ℝ), 0 < t → 1 / ((n + N0 : ℕ) : ℝ) < t / 2 →
        ∃ f : RealTest,
          (∀ x : E3, f x = ρ n (x 0 - t) * ψ M (x 1, x 2)) ∧
          HasCompactSupport (f : E3 → ℝ) ∧
          tsupport (f : E3 → ℝ) ⊆ openHalfSpace 0 e0 := by
      intro n M t ht hrad
      let fn : E3 → ℝ := fun x => ρ n (x 0 - t) * ψ M (x 1, x 2)
      have hfn_smooth : ContDiff ℝ ∞ fn := by
        have hc0 : ContDiff ℝ ∞ (fun x : E3 => x 0 - t) :=
          ((EuclideanSpace.proj (0 : Fin 3)).contDiff (𝕜 := ℝ) (n := ∞)).sub contDiff_const
        have hc12 : ContDiff ℝ ∞ (fun x : E3 => (x 1, x 2)) :=
          ((EuclideanSpace.proj (1 : Fin 3)).contDiff (𝕜 := ℝ) (n := ∞)).prodMk
            ((EuclideanSpace.proj (2 : Fin 3)).contDiff (𝕜 := ℝ) (n := ∞))
        have hψ_sm : ContDiff ℝ ∞ (ψ M) := by
          refine (hchi2D_smooth M).mul ?_
          refine Real.contDiff_exp.comp ?_
          exact ((contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).div_const (B ^ 2))
        exact ((hρ_smooth n).comp hc0).mul (hψ_sm.comp hc12)
      have hfn_supp : HasCompactSupport fn := by
        let R : ℝ := t + 1 / ((n + N0 : ℕ) : ℝ) + ((M : ℝ) + 2) + 1
        refine HasCompactSupport.of_support_subset_isCompact (cube_isCompact R) fun x hx => ?_
        simp only [Function.mem_support, ne_eq, fn, mul_eq_zero, not_or] at hx
        have h0_mem : x 0 - t ∈ Metric.closedBall (0 : ℝ) (1 / ((n + N0 : ℕ) : ℝ)) :=
          hρ_supp n (subset_tsupport _ hx.1)
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h0_mem
        have h12_ne : chi2D M (x 1, x 2) ≠ 0 := fun h0 => hx.2 (by simp [ψ, h0])
        obtain ⟨h1_lt, h2_lt⟩ := hchi2D_supp M (x 1, x 2) h12_ne
        show supNorm x ≤ R
        unfold supNorm
        have hx0 : |x 0| ≤ t + 1 / ((n + N0 : ℕ) : ℝ) := by
          have := abs_sub_abs_le_abs_sub (x 0) t; linarith [abs_of_pos ht]
        have hrad_nn : (0 : ℝ) ≤ 1 / ((n + N0 : ℕ) : ℝ) := by positivity
        exact max_le (by linarith [ht, hrad_nn]) (max_le (by linarith [ht, hrad_nn]) (by linarith [ht, hrad_nn]))
      refine ⟨ofSmoothCompact hfn_smooth hfn_supp, fun _ => rfl, hfn_supp, ?_⟩
      intro x hx
      have hsub : tsupport fn ⊆ {y : E3 | y 0 - t ∈ Metric.closedBall (0 : ℝ) (1 / ((n + N0 : ℕ) : ℝ))} := by
        refine closure_minimal ?_ (Metric.isClosed_closedBall.preimage
          ((EuclideanSpace.proj (0 : Fin 3)).continuous.sub continuous_const))
        intro y hy
        simp only [Function.mem_support, ne_eq, fn, mul_eq_zero, not_or] at hy
        exact hρ_supp n (subset_tsupport _ hy.1)
      have hx0 := hsub hx
      rw [mem_setOf_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx0
      have hinner : inner ℝ (x - 0) e0 = x 0 := by
        rw [sub_zero]; simp [e0, EuclideanSpace.inner_single_right]
      show 0 < inner ℝ (x - 0) e0
      rw [hinner]
      linarith
    -- Measure-preserving rewrite of E3 integral as ℝ × (ℝ × ℝ) iterated integral
    have hsplit_int : ∀ F : E3 → ℝ,
        Integrable F volume →
        ∫ x : E3, F x = ∫ x₀ : ℝ, ∫ u : ℝ × ℝ, F (e3SplitEquiv.symm (x₀, u)) := by
      intro F hF
      have h1 : ∫ x : E3, F x =
          ∫ p : ℝ × (ℝ × ℝ), F (e3SplitEquiv.symm p)
            ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
        rw [← e3SplitEquiv_measurePreserving.integral_comp e3SplitEquiv.measurableEmbedding
          (fun p : ℝ × (ℝ × ℝ) => F (e3SplitEquiv.symm p))]
        simp only [Function.comp_def, MeasurableEquiv.symm_apply_apply]
      rw [h1]
      have hF' : Integrable (fun p : ℝ × (ℝ × ℝ) => F (e3SplitEquiv.symm p))
          ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
        have hsymm := e3SplitEquiv_measurePreserving.symm e3SplitEquiv
        exact hsymm.integrable_comp_emb e3SplitEquiv.symm.measurableEmbedding |>.mpr hF
      exact integral_prod _ hF'
    have hsplit_refl : ∀ (y₀ : ℝ) (v : ℝ × ℝ),
        (planeReflection 0 e0).symm.apply (e3SplitEquiv.symm (y₀, v)) =
          e3SplitEquiv.symm (-y₀, v) := by
      intro y₀ v
      rw [planeReflection_symm_eq_apply he0, planeReflection_symm_apply he0]
      ext i
      have hinner : inner ℝ (e3SplitEquiv.symm (y₀, v) - 0) e0 = y₀ := by
        simp [sub_zero, e0, EuclideanSpace.inner_single_right, e3SplitEquiv]
      fin_cases i
      · have he00 : e0 0 = 1 := by simp [e0]
        change (e3SplitEquiv.symm (y₀, v)) 0 - 2 * inner ℝ (e3SplitEquiv.symm (y₀, v) - 0) e0 * e0 0 = -y₀
        rw [hinner, he00, mul_one]
        change y₀ - 2 * y₀ = -y₀; ring
      · have he01 : e0 1 = 0 := by simp [e0, EuclideanSpace.basisFun_apply]
        change (e3SplitEquiv.symm (y₀, v)) 1 - 2 * inner ℝ (e3SplitEquiv.symm (y₀, v) - 0) e0 * e0 1 = v.1
        rw [he01, mul_zero, sub_zero]; rfl
      · have he02 : e0 2 = 0 := by simp [e0, EuclideanSpace.basisFun_apply]
        change (e3SplitEquiv.symm (y₀, v)) 2 - 2 * inner ℝ (e3SplitEquiv.symm (y₀, v) - 0) e0 * e0 2 = v.2
        rw [he02, mul_zero, sub_zero]; rfl
    have hsplit_norm_diff : ∀ (x₀ y₀ : ℝ) (u v : ℝ × ℝ),
        ‖e3SplitEquiv.symm (x₀, u) - e3SplitEquiv.symm (y₀, v)‖ =
          Real.sqrt ((x₀ - y₀) ^ 2 + (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) := by
      intro x₀ y₀ u v
      rw [e3SplitEquiv_norm]
      congr 1
    -- Covariance pair formula and M → ∞ limit
    have hcov_pair_lim : ∀ (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
        (hra : 1 / ((n + N0 : ℕ) : ℝ) < a / 2) (hrb : 1 / ((n + N0 : ℕ) : ℝ) < b / 2)
        (fa fb : ℕ → RealTest)
        (hfa : ∀ M x, fa M x = ρ n (x 0 - a) * ψ M (x 1, x 2))
        (hfb : ∀ M x, fb M x = ρ n (x 0 - b) * ψ M (x 1, x 2)),
        Tendsto (fun M : ℕ => fieldCov ν (fa M) (motionTest (planeReflection 0 e0) (fb M))) atTop
          (𝓝 ((B ^ 2 * Real.pi / 4) *
            ∫ x₀ : ℝ, ∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀))) := by
      intro n a b ha hb hra hrb fa fb hfa hfb
      -- For each M, rewrite fieldCov as ∫ x₀, ∫ y₀, ρ n (x₀ - a) * ρ n (y₀ - b) * ∫ z, (∫ w, ψ M w * ψ M (w - z)) * k (√((x₀+y₀)² + |z|²))
      have hM_eq : ∀ M : ℕ,
          fieldCov ν (fa M) (motionTest (planeReflection 0 e0) (fb M)) =
          ∫ x₀ : ℝ, ∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) *
            ∫ z : ℝ × ℝ, (∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) *
              k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2)) := by
        intro M
        rw [hrep.2]
        -- Integrability of the compactly supported bounded 6D integrand (since x₀ + y₀ ≥ (a+b)/2 > 0 on support!)
        let δ0 : ℝ := (a + b) / 2
        have hδ0_pos : 0 < δ0 := by dsimp [δ0]; linarith
        have hk_bdd_away : ∀ r : ℝ, δ0 ≤ r → 0 ≤ k r ∧ k r ≤ C * max (δ0 ^ (-(3 / 2 : ℝ))) (1 / δ0) := by
          intro r hr
          have hr_pos : 0 < r := lt_of_lt_of_le hδ0_pos hr
          obtain ⟨hnn, hle1, hge1⟩ := hk_bdd r hr_pos
          refine ⟨hnn, ?_⟩
          by_cases hr1 : r ≤ 1
          · exact (hle1 hr1).trans (mul_le_mul_of_nonneg_left
              ((Real.rpow_le_rpow_of_nonpos hδ0_pos hr (by norm_num)).trans (le_max_left _ _)) hC_pos.le)
          · have h1 := hge1 (le_of_not_ge hr1)
            have hdiv : C / r ≤ C * (1 / δ0) := by
              rw [mul_one_div]; exact div_le_div_of_nonneg_left hC_pos.le hδ0_pos hr
            exact h1.trans (hdiv.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le))
        -- For every x, y in support of fa M x * fb M (θ₀ y), ‖x - y‖ ≥ δ0!
        have hdist_ge : ∀ x y : E3, fa M x * motionTest (planeReflection 0 e0) (fb M) y ≠ 0 →
            δ0 ≤ ‖x - y‖ := by
          intro x y hne
          rw [hfa M x, motionTest_apply, hfb M] at hne
          have h1 : ρ n (x 0 - a) ≠ 0 := fun h0 => hne (by simp [h0])
          have h2 : ρ n (((planeReflection 0 e0).symm.apply y) 0 - b) ≠ 0 := fun h0 => hne (by simp [h0])
          have hx0 := hρ_supp n (subset_tsupport _ h1)
          have hy0 := hρ_supp n (subset_tsupport _ h2)
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx0 hy0
          have hrefl0 : ((planeReflection 0 e0).symm.apply y) 0 = -(y 0) := by
            rw [planeReflection_symm_eq_apply he0, planeReflection_symm_apply he0]
            have he00 : e0 0 = 1 := by simp [e0]
            have hin : inner ℝ (y - 0) e0 = y 0 := by simp [sub_zero, e0, EuclideanSpace.inner_single_right]
            change y 0 - 2 * inner ℝ (y - 0) e0 * e0 0 = -y 0
            rw [hin, he00]; ring
          rw [hrefl0] at hy0
          have hdiff0 : δ0 ≤ x 0 - y 0 := by dsimp [δ0]; linarith
          calc δ0 ≤ |x 0 - y 0| := hdiff0.trans (le_abs_self _)
            _ ≤ supNorm (x - y) := le_max_left _ _
            _ ≤ ‖x - y‖ := supNorm_le_norm (x - y)
        -- Split x and y integrals via e3SplitEquiv
        have hloc_sub : ∀ x : E3, LocallyIntegrable (fun y : E3 => k ‖x - y‖) volume := by
          intro x y
          obtain ⟨s, hs, hint⟩ := hrep.1 (x - y)
          refine ⟨(fun z => x - z) ⁻¹' s,
            (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds hs, ?_⟩
          exact ((Measure.measurePreserving_sub_left volume x).integrableOn_comp_preimage
            (Homeomorph.subLeft x).measurableEmbedding).mpr hint
        have hint_y : ∀ x : E3, Integrable (fun y : E3 =>
            fa M x * motionTest (planeReflection 0 e0) (fb M) y * k ‖x - y‖) volume := by
          intro x
          have hcomp : HasCompactSupport (fun y : E3 => motionTest (planeReflection 0 e0) (fb M) y) := by
            have hfb_c : HasCompactSupport (fb M : E3 → ℝ) := by
              let R0 : ℝ := b + 1 / ((n + N0 : ℕ) : ℝ) + ((M : ℝ) + 2) + 1
              refine HasCompactSupport.of_support_subset_isCompact (cube_isCompact R0) fun z hz => ?_
              simp only [Function.mem_support, ne_eq, hfb M z, mul_eq_zero, not_or] at hz
              have h0m := hρ_supp n (subset_tsupport _ hz.1)
              rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h0m
              have h12n : chi2D M (z 1, z 2) ≠ 0 := fun h0 => hz.2 (by simp [ψ, h0])
              obtain ⟨h1_lt, h2_lt⟩ := hchi2D_supp M (z 1, z 2) h12n
              show supNorm z ≤ R0; unfold supNorm
              have hz0 : |z 0| ≤ b + 1 / ((n + N0 : ℕ) : ℝ) := by
                have := abs_sub_abs_le_abs_sub (z 0) b; linarith [abs_of_pos hb]
              have hrad_nn : (0 : ℝ) ≤ 1 / ((n + N0 : ℕ) : ℝ) := by positivity
              exact max_le (by linarith [hb, hrad_nn]) (max_le (by linarith [hb, hrad_nn]) (by linarith [hb, hrad_nn]))
            exact motionTest_hasCompactSupport (planeReflection 0 e0) hfb_c
          have hprod_int : Integrable (fun y : E3 =>
              (fa M x * motionTest (planeReflection 0 e0) (fb M) y) * k ‖x - y‖) volume :=
            (hloc_sub x).integrable_smul_left_of_hasCompactSupport
              (continuous_const.mul (motionTest (planeReflection 0 e0) (fb M)).continuous)
              hcomp.mul_left
          exact hprod_int
        have hint_x : Integrable (fun x : E3 => ∫ y : E3,
            fa M x * motionTest (planeReflection 0 e0) (fb M) y * k ‖x - y‖) volume := by
          let K0 : ℝ := C * max (δ0 ^ (-(3 / 2 : ℝ))) (1 / δ0)
          have hdom : Integrable (fun x : E3 =>
              (K0 * ∫ y : E3, |motionTest (planeReflection 0 e0) (fb M) y|) * |fa M x|) volume :=
            (fa M).integrable.abs.const_mul _
          have hmeas_x : AEStronglyMeasurable (fun x : E3 => ∫ y : E3,
              fa M x * motionTest (planeReflection 0 e0) (fb M) y * k ‖x - y‖) volume := by
            have hk_sub : Measurable (fun p : E3 × E3 => k ‖p.1 - p.2‖) :=
              hk_meas.comp (continuous_norm.measurable.comp (continuous_fst.sub continuous_snd).measurable)
            have hprod_m : Measurable (fun p : E3 × E3 =>
                fa M p.1 * motionTest (planeReflection 0 e0) (fb M) p.2 * k ‖p.1 - p.2‖) :=
              (((fa M).continuous.measurable.comp measurable_fst).mul
                ((motionTest (planeReflection 0 e0) (fb M)).continuous.measurable.comp measurable_snd)).mul hk_sub
            exact hprod_m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
          refine hdom.mono' hmeas_x (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs]
          calc |∫ y : E3, fa M x * motionTest (planeReflection 0 e0) (fb M) y * k ‖x - y‖|
              ≤ ∫ y : E3, |fa M x * motionTest (planeReflection 0 e0) (fb M) y * k ‖x - y‖| := by
                simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (fun y : E3 => fa M x * motionTest (planeReflection 0 e0) (fb M) y * k ‖x - y‖)
            _ ≤ ∫ y : E3, (K0 * |fa M x|) * |motionTest (planeReflection 0 e0) (fb M) y| := by
                refine integral_mono (hint_y x).abs
                  ((motionTest (planeReflection 0 e0) (fb M)).integrable.abs.const_mul _) fun y => ?_
                by_cases h0 : fa M x * motionTest (planeReflection 0 e0) (fb M) y = 0
                · rw [h0, zero_mul, abs_zero]
                  exact mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (abs_nonneg _)
                · have hkb := hk_bdd_away ‖x - y‖ (hdist_ge x y h0)
                  rw [abs_mul, abs_mul, abs_of_nonneg hkb.1]
                  calc |fa M x| * |motionTest (planeReflection 0 e0) (fb M) y| * k ‖x - y‖
                      ≤ |fa M x| * |motionTest (planeReflection 0 e0) (fb M) y| * K0 :=
                        mul_le_mul_of_nonneg_left hkb.2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                    _ = K0 * |fa M x| * |motionTest (planeReflection 0 e0) (fb M) y| := by ring
            _ = (K0 * ∫ y : E3, |motionTest (planeReflection 0 e0) (fb M) y|) * |fa M x| := by
                rw [integral_const_mul]; ring
        rw [hsplit_int _ hint_x]
        refine integral_congr_ae (Eventually.of_forall fun x₀ => ?_)
        -- Split y integral inside each (x₀, u), negate y₀, substitute v = u - z, and swap (u, y₀, z)
        have hinner_u : ∀ u : ℝ × ℝ,
            (∫ y : E3, fa M (e3SplitEquiv.symm (x₀, u)) *
              motionTest (planeReflection 0 e0) (fb M) y *
              k ‖e3SplitEquiv.symm (x₀, u) - y‖) =
            ∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) *
              ∫ z : ℝ × ℝ, ψ M u * ψ M (u - z) *
                k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2)) := by
          intro u
          rw [hsplit_int _ (hint_y _)]
          rw [← integral_neg_eq_self (f := fun y₀ : ℝ =>
            ∫ v : ℝ × ℝ, fa M (e3SplitEquiv.symm (x₀, u)) *
              motionTest (planeReflection 0 e0) (fb M) (e3SplitEquiv.symm (y₀, v)) *
              k ‖e3SplitEquiv.symm (x₀, u) - e3SplitEquiv.symm (y₀, v)‖)]
          refine integral_congr_ae (Eventually.of_forall fun y₀ => ?_)
          dsimp only
          rw [← integral_sub_left_eq_self (μ := (volume : Measure (ℝ × ℝ))) (fun v : ℝ × ℝ =>
            fa M (e3SplitEquiv.symm (x₀, u)) *
              motionTest (planeReflection 0 e0) (fb M) (e3SplitEquiv.symm (-y₀, v)) *
              k ‖e3SplitEquiv.symm (x₀, u) - e3SplitEquiv.symm (-y₀, v)‖) u]
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only
          rw [hfa M, motionTest_apply, hsplit_refl, neg_neg, hfb M, hsplit_norm_diff]
          have h1 : (e3SplitEquiv.symm (x₀, u)) 0 = x₀ := rfl
          have h2 : (e3SplitEquiv.symm (x₀, u)) 1 = u.1 := rfl
          have h3 : (e3SplitEquiv.symm (x₀, u)) 2 = u.2 := rfl
          have h4 : (e3SplitEquiv.symm (y₀, u - z)) 0 = y₀ := rfl
          have h5 : (e3SplitEquiv.symm (y₀, u - z)) 1 = (u - z).1 := rfl
          have h6 : (e3SplitEquiv.symm (y₀, u - z)) 2 = (u - z).2 := rfl
          rw [h1, h2, h3, h4, h5, h6]
          have hsub_eq : (x₀ - -y₀) ^ 2 + (u.1 - (u - z).1) ^ 2 + (u.2 - (u - z).2) ^ 2 =
              (x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2 := by
            simp only [Prod.fst_sub, Prod.snd_sub]; ring
          rw [hsub_eq]; ring
        simp_rw [hinner_u]
        -- Swap ∫ u and ∫ y₀, then pull ρ n (x₀ - a) * ρ n (y₀ - b) out, then swap ∫ u and ∫ z!
        let K0 : ℝ := C * max (δ0 ^ (-(3 / 2 : ℝ))) (1 / δ0)
        have hψ_nn : ∀ w, 0 ≤ ψ M w := fun w =>
          mul_nonneg (hchi2D_nn M w) (Real.exp_pos _).le
        have hψ_le_gB : ∀ w, ψ M w ≤ gB w := fun w => by
          dsimp [ψ]
          calc chi2D M w * gB w ≤ 1 * gB w :=
                mul_le_mul_of_nonneg_right (hchi2D_le1 M w) (Real.exp_pos _).le
            _ = gB w := one_mul _
        have hgB_int : Integrable gB volume := by
          have h1D : Integrable (fun t : ℝ => Real.exp (-(2 / B ^ 2) * t ^ 2)) volume :=
            integrable_exp_neg_mul_sq (by positivity)
          have hprod : Integrable (fun w : ℝ × ℝ =>
              Real.exp (-(2 / B ^ 2) * w.1 ^ 2) * Real.exp (-(2 / B ^ 2) * w.2 ^ 2)) volume :=
            h1D.mul_prod h1D
          exact hprod.congr (Eventually.of_forall fun w => by
            dsimp [gB]; rw [← Real.exp_add]; congr 1; ring)
        have hψ_int : Integrable (ψ M) volume :=
          hgB_int.mono' ((hchi2D_cont M).mul
            (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
            (Eventually.of_forall fun w => by
              rw [Real.norm_of_nonneg (hψ_nn w)]
              exact hψ_le_gB w)
        -- Joint integrability of (u, (y₀, z)) ↦ ρ n (x₀ - a) * ρ n (y₀ - b) * ψ M u * ψ M (u - z) * k (...)
        have hjoint_y₀z : ∀ y₀ : ℝ,
            Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
              ρ n (x₀ - a) * ρ n (y₀ - b) * (ψ M p.1 * ψ M (p.1 - p.2) *
                k (Real.sqrt ((x₀ + y₀) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))))
              (volume.prod volume) := by
          intro y₀
          by_cases hρ0 : ρ n (x₀ - a) * ρ n (y₀ - b) = 0
          · simp [hρ0]
          · have hx0m := hρ_supp n (subset_tsupport _ (fun h => hρ0 (mul_eq_zero.mpr (Or.inl h))))
            have hy0m := hρ_supp n (subset_tsupport _ (fun h => hρ0 (mul_eq_zero.mpr (Or.inr h))))
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx0m hy0m
            have hsum_ge : δ0 ≤ x₀ + y₀ := by dsimp [δ0]; linarith [hra, hrb]
            -- Bound by (ρ n (x₀ - a) * ρ n (y₀ - b) * K0) * gB p.1 * gB (p.1 - p.2)
            have hdom_gB : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
                (ρ n (x₀ - a) * ρ n (y₀ - b) * K0) * (gB p.1 * gB (p.1 - p.2)))
                (volume.prod volume) := by
              have hprod : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => gB p.1 * gB p.2)
                  (volume.prod volume) := hgB_int.mul_prod hgB_int
              have hmp : MeasurePreserving (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1, p.1 - p.2))
                  (volume.prod volume) (volume.prod volume) := by
                refine ⟨by fun_prop, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
                rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
                have hmeas_pre : MeasurableSet ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1, p.1 - p.2)) ⁻¹' (s ×ˢ t)) :=
                  (hs.prod ht).preimage (by fun_prop)
                rw [Measure.prod_apply hmeas_pre]
                have hsec : ∀ w : ℝ × ℝ,
                    volume (Prod.mk w ⁻¹' ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1, p.1 - p.2)) ⁻¹' (s ×ˢ t))) =
                    s.indicator (fun _ => volume t) w := by
                  intro w
                  by_cases hw : w ∈ s
                  · rw [Set.indicator_of_mem hw]
                    have heq : Prod.mk w ⁻¹' ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1, p.1 - p.2)) ⁻¹' (s ×ˢ t)) =
                        (fun v : ℝ × ℝ => w - v) ⁻¹' t := by
                      ext v; simp [hw]
                    rw [heq]
                    exact (Measure.measurePreserving_sub_left (volume : Measure (ℝ × ℝ)) w).measure_preimage ht.nullMeasurableSet
                  · rw [Set.indicator_of_notMem hw]
                    have heq : Prod.mk w ⁻¹' ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1, p.1 - p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
                      ext v; simp [hw]
                    rw [heq, measure_empty]
                simp_rw [hsec]
                rw [lintegral_indicator hs, setLIntegral_const, mul_comm]
              exact (hmp.integrable_comp_of_integrable hprod).const_mul
                (ρ n (x₀ - a) * ρ n (y₀ - b) * K0)
            refine hdom_gB.mono' ?_ (Eventually.of_forall fun p => ?_)
            · have hk_m : AEStronglyMeasurable (fun z : ℝ × ℝ =>
                  k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2))) volume :=
                (hk_meas.comp (Real.continuous_sqrt.measurable.comp (by fun_prop))).aestronglyMeasurable
              have hgB_c : Continuous gB := by unfold gB; fun_prop
              have hψ_c : Continuous (ψ M) := (hchi2D_cont M).mul hgB_c
              have h1 : AEStronglyMeasurable
                  (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
                    (ρ n (x₀ - a) * ρ n (y₀ - b) * (ψ M p.1 * ψ M (p.1 - p.2))) *
                    k (Real.sqrt ((x₀ + y₀) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)))
                  (volume.prod volume) :=
                ((continuous_const.mul ((hψ_c.comp continuous_fst).mul
                  (hψ_c.comp (continuous_fst.sub continuous_snd)))).aestronglyMeasurable.mul
                  (hk_m.comp_snd (μ := volume)))
              exact h1.congr (Eventually.of_forall fun p => by dsimp only; ring)
            · have hrad_ge : δ0 ≤ Real.sqrt ((x₀ + y₀) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) :=
                (Real.le_sqrt hδ0_pos.le (by positivity)).mpr (by nlinarith)
              have hkb := hk_bdd_away _ hrad_ge
              rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hρ_nn n _) (hρ_nn n _))
                (mul_nonneg (mul_nonneg (hψ_nn _) (hψ_nn _)) hkb.1))]
              have h1 := mul_le_mul (hψ_le_gB p.1) (hψ_le_gB (p.1 - p.2)) (hψ_nn _) (Real.exp_pos _).le
              calc ρ n (x₀ - a) * ρ n (y₀ - b) * (ψ M p.1 * ψ M (p.1 - p.2) *
                    k (Real.sqrt ((x₀ + y₀) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)))
                  ≤ ρ n (x₀ - a) * ρ n (y₀ - b) * (gB p.1 * gB (p.1 - p.2) * K0) := by
                    refine mul_le_mul_of_nonneg_left
                      (mul_le_mul h1 hkb.2 hkb.1 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
                      (mul_nonneg (hρ_nn n _) (hρ_nn n _))
                _ = ρ n (x₀ - a) * ρ n (y₀ - b) * K0 * (gB p.1 * gB (p.1 - p.2)) := by ring
        -- Joint integrability in (u, y₀) to swap ∫ u and ∫ y₀!
        have hjoint_uy₀ : Integrable (fun p : (ℝ × ℝ) × ℝ =>
            ρ n (x₀ - a) * ρ n (p.2 - b) *
              ∫ z : ℝ × ℝ, ψ M p.1 * ψ M (p.1 - z) *
                k (Real.sqrt ((x₀ + p.2) ^ 2 + z.1 ^ 2 + z.2 ^ 2)))
            (volume.prod volume) := by
          have hρ_int_b : Integrable (fun y₀ : ℝ => ρ n (y₀ - b)) volume :=
            ((bump1D n).continuous_normed.integrable_of_hasCompactSupport
              (bump1D n).hasCompactSupport_normed).comp_sub_right b
          have hdom_uy : Integrable (fun p : (ℝ × ℝ) × ℝ =>
              (ρ n (x₀ - a) * K0 * ∫ w : ℝ × ℝ, gB w) * (gB p.1 * ρ n (p.2 - b)))
              (volume.prod volume) :=
            (hgB_int.mul_prod hρ_int_b).const_mul _
          have hmeas_uy : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ =>
              ρ n (x₀ - a) * ρ n (p.2 - b) *
                ∫ z : ℝ × ℝ, ψ M p.1 * ψ M (p.1 - z) *
                  k (Real.sqrt ((x₀ + p.2) ^ 2 + z.1 ^ 2 + z.2 ^ 2)))
              (volume.prod volume) := by
            have h3_meas : Measurable (fun q : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
                ρ n (x₀ - a) * ρ n (q.1.2 - b) * (ψ M q.1.1 * ψ M (q.1.1 - q.2) *
                  k (Real.sqrt ((x₀ + q.1.2) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)))) := by
              have hψ_m : Measurable (ψ M) := ((hchi2D_cont M).mul
                (Real.continuous_exp.comp (by fun_prop))).measurable
              have hρ_m : Measurable (ρ n) := (bump1D n).continuous_normed.measurable
              have hk_3 : Measurable (fun q : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
                  k (Real.sqrt ((x₀ + q.1.2) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))) :=
                hk_meas.comp (Real.continuous_sqrt.measurable.comp (by fun_prop))
              exact ((measurable_const.mul (hρ_m.comp (by fun_prop))).mul
                ((hψ_m.comp (by fun_prop)).mul (hψ_m.comp (by fun_prop)) |>.mul hk_3))
            have h1 := h3_meas.aestronglyMeasurable.integral_prod_right' (μ := volume.prod volume) (ν := volume)
            refine h1.congr (Eventually.of_forall fun p => ?_)
            dsimp only; exact integral_const_mul _ _
          refine hdom_uy.mono' hmeas_uy (Eventually.of_forall fun p => ?_)
          by_cases hρ0 : ρ n (x₀ - a) * ρ n (p.2 - b) = 0
          · rw [hρ0, zero_mul, norm_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (hρ_nn n _) (by positivity))
              (integral_nonneg fun _ => (Real.exp_pos _).le))
              (mul_nonneg (Real.exp_pos _).le (hρ_nn n _))
          · have hx0m := hρ_supp n (subset_tsupport _ (fun h => hρ0 (mul_eq_zero.mpr (Or.inl h))))
            have hy0m := hρ_supp n (subset_tsupport _ (fun h => hρ0 (mul_eq_zero.mpr (Or.inr h))))
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx0m hy0m
            have hsum_ge : δ0 ≤ x₀ + p.2 := by dsimp [δ0]; linarith [hra, hrb]
            have hint_z : Integrable (fun z : ℝ × ℝ => ψ M p.1 * ψ M (p.1 - z) *
                k (Real.sqrt ((x₀ + p.2) ^ 2 + z.1 ^ 2 + z.2 ^ 2))) volume := by
              have hdom_z : Integrable (fun z : ℝ × ℝ => (gB p.1 * K0) * gB (p.1 - z)) volume :=
                (hgB_int.comp_sub_left p.1).const_mul _
              refine hdom_z.mono' ?_ (Eventually.of_forall fun z => ?_)
              · have hψ_m : Measurable (ψ M) := ((hchi2D_cont M).mul
                  (Real.continuous_exp.comp (by fun_prop))).measurable
                exact ((measurable_const.mul (hψ_m.comp (by fun_prop))).mul
                  (hk_meas.comp (Real.continuous_sqrt.measurable.comp (by fun_prop)))).aestronglyMeasurable
              · have hrad_ge : δ0 ≤ Real.sqrt ((x₀ + p.2) ^ 2 + z.1 ^ 2 + z.2 ^ 2) :=
                  (Real.le_sqrt hδ0_pos.le (by positivity)).mpr (by nlinarith)
                have hkb := hk_bdd_away _ hrad_ge
                rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hψ_nn _) (hψ_nn _)) hkb.1)]
                calc ψ M p.1 * ψ M (p.1 - z) * k (Real.sqrt ((x₀ + p.2) ^ 2 + z.1 ^ 2 + z.2 ^ 2))
                    ≤ gB p.1 * gB (p.1 - z) * K0 :=
                      mul_le_mul (mul_le_mul (hψ_le_gB _) (hψ_le_gB _) (hψ_nn _) (Real.exp_pos _).le)
                        hkb.2 hkb.1 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                  _ = gB p.1 * K0 * gB (p.1 - z) := by ring
            have hnn_int : 0 ≤ ∫ z : ℝ × ℝ, ψ M p.1 * ψ M (p.1 - z) *
                k (Real.sqrt ((x₀ + p.2) ^ 2 + z.1 ^ 2 + z.2 ^ 2)) :=
              integral_nonneg fun z => by
                have hrad_ge : δ0 ≤ Real.sqrt ((x₀ + p.2) ^ 2 + z.1 ^ 2 + z.2 ^ 2) :=
                  (Real.le_sqrt hδ0_pos.le (by positivity)).mpr (by nlinarith)
                exact mul_nonneg (mul_nonneg (hψ_nn _) (hψ_nn _)) (hk_bdd_away _ hrad_ge).1
            rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hρ_nn n _) (hρ_nn n _)) hnn_int)]
            have hle_z : ∫ z : ℝ × ℝ, ψ M p.1 * ψ M (p.1 - z) *
                k (Real.sqrt ((x₀ + p.2) ^ 2 + z.1 ^ 2 + z.2 ^ 2)) ≤
                gB p.1 * K0 * ∫ w : ℝ × ℝ, gB w := by
              calc ∫ z : ℝ × ℝ, ψ M p.1 * ψ M (p.1 - z) *
                    k (Real.sqrt ((x₀ + p.2) ^ 2 + z.1 ^ 2 + z.2 ^ 2))
                  ≤ ∫ z : ℝ × ℝ, (gB p.1 * K0) * gB (p.1 - z) := by
                    refine integral_mono hint_z ((hgB_int.comp_sub_left p.1).const_mul _) fun z => ?_
                    have hrad_ge : δ0 ≤ Real.sqrt ((x₀ + p.2) ^ 2 + z.1 ^ 2 + z.2 ^ 2) :=
                      (Real.le_sqrt hδ0_pos.le (by positivity)).mpr (by nlinarith)
                    have hkb := hk_bdd_away _ hrad_ge
                    calc ψ M p.1 * ψ M (p.1 - z) * k (Real.sqrt ((x₀ + p.2) ^ 2 + z.1 ^ 2 + z.2 ^ 2))
                        ≤ gB p.1 * gB (p.1 - z) * K0 :=
                          mul_le_mul (mul_le_mul (hψ_le_gB _) (hψ_le_gB _) (hψ_nn _) (Real.exp_pos _).le)
                            hkb.2 hkb.1 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                      _ = gB p.1 * K0 * gB (p.1 - z) := by ring
                _ = gB p.1 * K0 * ∫ z : ℝ × ℝ, gB (p.1 - z) := integral_const_mul _ _
                _ = gB p.1 * K0 * ∫ w : ℝ × ℝ, gB w := by rw [integral_sub_left_eq_self]
            calc ρ n (x₀ - a) * ρ n (p.2 - b) *
                  ∫ z : ℝ × ℝ, ψ M p.1 * ψ M (p.1 - z) *
                    k (Real.sqrt ((x₀ + p.2) ^ 2 + z.1 ^ 2 + z.2 ^ 2))
                ≤ ρ n (x₀ - a) * ρ n (p.2 - b) * (gB p.1 * K0 * ∫ w : ℝ × ℝ, gB w) :=
                  mul_le_mul_of_nonneg_left hle_z (mul_nonneg (hρ_nn n _) (hρ_nn n _))
              _ = ρ n (x₀ - a) * K0 * (∫ w : ℝ × ℝ, gB w) * (gB p.1 * ρ n (p.2 - b)) := by ring
        rw [integral_integral_swap hjoint_uy₀]
        refine integral_congr_ae (Eventually.of_forall fun y₀ => ?_)
        dsimp only
        have hswap_uz : ∫ u : ℝ × ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) *
              ∫ z : ℝ × ℝ, ψ M u * ψ M (u - z) *
                k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2)) =
            ∫ z : ℝ × ℝ, ∫ u : ℝ × ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) *
              (ψ M u * ψ M (u - z) * k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2))) := by
          have hpull : ∀ u : ℝ × ℝ,
              ρ n (x₀ - a) * ρ n (y₀ - b) *
                ∫ z : ℝ × ℝ, ψ M u * ψ M (u - z) *
                  k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2)) =
              ∫ z : ℝ × ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) *
                (ψ M u * ψ M (u - z) * k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2))) :=
            fun u => (integral_const_mul _ _).symm
          simp_rw [hpull]
          exact integral_integral_swap (hjoint_y₀z y₀)
        rw [hswap_uz, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        have hinner_pull : (fun u : ℝ × ℝ => ρ n (x₀ - a) * ρ n (y₀ - b) *
            (ψ M u * ψ M (u - z) * k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2)))) =
            fun u => (ρ n (x₀ - a) * ρ n (y₀ - b) * k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2))) *
              (ψ M u * ψ M (u - z)) := by funext u; ring
        rw [hinner_pull, integral_const_mul]
        ring
      simp_rw [hM_eq]
      -- Now send M → ∞ by dominated convergence (using gaussian_autocorr_2D + hH_polar)!
      let δ0 : ℝ := (a + b) / 2
      have hδ0_pos : 0 < δ0 := by dsimp [δ0]; linarith
      let K0 : ℝ := C * max (δ0 ^ (-(3 / 2 : ℝ))) (1 / δ0)
      have hgB_int : Integrable gB volume := by
        have h1D : Integrable (fun t : ℝ => Real.exp (-(2 / B ^ 2) * t ^ 2)) volume :=
          integrable_exp_neg_mul_sq (by positivity)
        exact (h1D.mul_prod h1D).congr (Eventually.of_forall fun w => by
          dsimp [gB]; rw [← Real.exp_add]; congr 1; ring)
      have hρ_int_a : Integrable (fun x₀ : ℝ => ρ n (x₀ - a)) volume :=
        ((bump1D n).continuous_normed.integrable_of_hasCompactSupport
          (bump1D n).hasCompactSupport_normed).comp_sub_right a
      have hρ_int_b : Integrable (fun y₀ : ℝ => ρ n (y₀ - b)) volume :=
        ((bump1D n).continuous_normed.integrable_of_hasCompactSupport
          (bump1D n).hasCompactSupport_normed).comp_sub_right b
      -- Bound for each (x₀, y₀) on support of ρ n (x₀ - a) * ρ n (y₀ - b):
      -- ∫ z, (∫ w, ψ M w * ψ M (w - z)) * k (√((x₀+y₀)² + |z|²)) → (B² π / 4) * H B (x₀ + y₀)
      have hinner_lim : ∀ x₀ y₀ : ℝ, δ0 ≤ x₀ + y₀ →
          Tendsto (fun M : ℕ =>
            ∫ z : ℝ × ℝ, (∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) *
              k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2)))
            atTop (𝓝 ((B ^ 2 * Real.pi / 4) * H B (x₀ + y₀))) := by
        intro x₀ y₀ hsum_ge
        have hxy_pos : 0 < x₀ + y₀ := lt_of_lt_of_le hδ0_pos hsum_ge
        rw [hH_polar B (x₀ + y₀) hB hxy_pos, ← integral_const_mul]
        have hdom_z : Integrable (fun z : ℝ × ℝ =>
            (B ^ 2 * Real.pi / 4) * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2) *
              k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2))) volume := by
          have hk_le : ∀ z : ℝ × ℝ, 0 ≤ k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2)) ∧
              k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2)) ≤ K0 := fun z => by
            have hrad_ge : δ0 ≤ Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2) :=
              (Real.le_sqrt hδ0_pos.le (by positivity)).mpr (by nlinarith)
            have hr_pos : 0 < Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2) :=
              lt_of_lt_of_le hδ0_pos hrad_ge
            obtain ⟨hnn, hle1, hge1⟩ := hk_bdd _ hr_pos
            refine ⟨hnn, ?_⟩
            by_cases hr1 : Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2) ≤ 1
            · exact (hle1 hr1).trans (mul_le_mul_of_nonneg_left
                ((Real.rpow_le_rpow_of_nonpos hδ0_pos hrad_ge (by norm_num)).trans (le_max_left _ _))
                hC_pos.le)
            · have h1 := hge1 (le_of_not_ge hr1)
              have hdiv : C / Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2) ≤ C * (1 / δ0) := by
                rw [mul_one_div]; exact div_le_div_of_nonneg_left hC_pos.le hδ0_pos hrad_ge
              exact h1.trans (hdiv.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le))
          have hg2_int : Integrable (fun z : ℝ × ℝ => Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2)) volume := by
            have h1D : Integrable (fun t : ℝ => Real.exp (-(1 / B ^ 2) * t ^ 2)) volume :=
              integrable_exp_neg_mul_sq (by positivity)
            exact (h1D.mul_prod h1D).congr (Eventually.of_forall fun z => by
              dsimp only; rw [← Real.exp_add]; congr 1; ring)
          refine (hg2_int.const_mul ((B ^ 2 * Real.pi / 4) * K0)).mono' ?_ (Eventually.of_forall fun z => ?_)
          · exact ((measurable_const.mul (Real.continuous_exp.measurable.comp (by fun_prop))).mul
              (hk_meas.comp (Real.continuous_sqrt.measurable.comp (by fun_prop)))).aestronglyMeasurable
          · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (hk_le z).1)]
            calc B ^ 2 * Real.pi / 4 * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2) *
                  k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2))
                ≤ B ^ 2 * Real.pi / 4 * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2) * K0 :=
                  mul_le_mul_of_nonneg_left (hk_le z).2 (mul_nonneg (by positivity) (Real.exp_pos _).le)
              _ = B ^ 2 * Real.pi / 4 * K0 * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2) := by ring
        refine tendsto_integral_of_dominated_convergence _ ?_ hdom_z ?_ ?_
        · intro M
          have hψ_m : Measurable (ψ M) := ((hchi2D_cont M).mul
            (Real.continuous_exp.comp (by fun_prop))).measurable
          have hconv_m : AEStronglyMeasurable (fun z : ℝ × ℝ => ∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) volume := by
            have h2m : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ψ M p.2 * ψ M (p.2 - p.1)) :=
              (hψ_m.comp measurable_snd).mul (hψ_m.comp (measurable_snd.sub measurable_fst))
            exact h2m.aestronglyMeasurable.integral_prod_right'
          exact hconv_m.mul (hk_meas.comp (Real.continuous_sqrt.measurable.comp (by fun_prop))).aestronglyMeasurable
        · intro M
          refine Eventually.of_forall fun z => ?_
          have hrad_pos : 0 < Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2) :=
            Real.sqrt_pos.mpr (by positivity)
          have hψ_nn : ∀ w, 0 ≤ ψ M w := fun w => mul_nonneg (hchi2D_nn M w) (Real.exp_pos _).le
          have hψ_le : ∀ w, ψ M w ≤ gB w := fun w => by
            dsimp [ψ]; calc chi2D M w * gB w ≤ 1 * gB w :=
              mul_le_mul_of_nonneg_right (hchi2D_le1 M w) (Real.exp_pos _).le
              _ = gB w := one_mul _
          have hconv_nn : 0 ≤ ∫ w : ℝ × ℝ, ψ M w * ψ M (w - z) :=
            integral_nonneg fun w => mul_nonneg (hψ_nn w) (hψ_nn (w - z))
          have hconv_le : ∫ w : ℝ × ℝ, ψ M w * ψ M (w - z) ≤
              (B ^ 2 * Real.pi / 4) * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2) := by
            rw [← gaussian_autocorr_2D hBpos z]
            have hgB_cont : Continuous gB := by unfold gB; fun_prop
            have hψ_cont : Continuous (ψ M) := (hchi2D_cont M).mul hgB_cont
            have hgB_prod_int : Integrable (fun w : ℝ × ℝ => gB w * gB (w - z)) volume := by
              refine hgB_int.mono' (hgB_cont.mul (hgB_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
                (Eventually.of_forall fun w => ?_)
              rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
              have hle1 : gB (w - z) ≤ 1 :=
                Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg B))
              calc gB w * gB (w - z) ≤ gB w * 1 := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
                _ = gB w := mul_one _
            have hψ_prod_int : Integrable (fun w : ℝ × ℝ => ψ M w * ψ M (w - z)) volume :=
              hgB_prod_int.mono'
                (hψ_cont.mul (hψ_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
                (Eventually.of_forall fun w => by
                  rw [Real.norm_of_nonneg (mul_nonneg (hψ_nn _) (hψ_nn _))]
                  exact mul_le_mul (hψ_le _) (hψ_le _) (hψ_nn _) (Real.exp_pos _).le)
            exact integral_mono hψ_prod_int hgB_prod_int fun w =>
              mul_le_mul (hψ_le _) (hψ_le _) (hψ_nn _) (Real.exp_pos _).le
          rw [Real.norm_of_nonneg (mul_nonneg hconv_nn (hk_bdd _ hrad_pos).1)]
          exact mul_le_mul_of_nonneg_right hconv_le (hk_bdd _ hrad_pos).1
        · refine Eventually.of_forall fun z => ?_
          have hconv_lim : Tendsto (fun M : ℕ => ∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) atTop
              (𝓝 ((B ^ 2 * Real.pi / 4) * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2))) := by
            rw [← gaussian_autocorr_2D hBpos z]
            have hgB_cont : Continuous gB := by unfold gB; fun_prop
            have hgB_prod_int : Integrable (fun w : ℝ × ℝ => gB w * gB (w - z)) volume := by
              refine hgB_int.mono' (hgB_cont.mul (hgB_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
                (Eventually.of_forall fun w => ?_)
              rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
              have hle1 : gB (w - z) ≤ 1 :=
                Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg B))
              calc gB w * gB (w - z) ≤ gB w * 1 := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
                _ = gB w := mul_one _
            refine tendsto_integral_of_dominated_convergence (fun w => gB w * gB (w - z)) ?_
              hgB_prod_int ?_ ?_
            · intro M
              have hψ_cont : Continuous (ψ M) := (hchi2D_cont M).mul hgB_cont
              exact (hψ_cont.mul (hψ_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
            · intro M
              refine Eventually.of_forall fun w => ?_
              have hψ_nn : ∀ v, 0 ≤ ψ M v := fun v => mul_nonneg (hchi2D_nn M v) (Real.exp_pos _).le
              have hψ_le : ∀ v, ψ M v ≤ gB v := fun v => by
                dsimp [ψ]; calc chi2D M v * gB v ≤ 1 * gB v :=
                  mul_le_mul_of_nonneg_right (hchi2D_le1 M v) (Real.exp_pos _).le
                  _ = gB v := one_mul _
              rw [Real.norm_of_nonneg (mul_nonneg (hψ_nn _) (hψ_nn _))]
              exact mul_le_mul (hψ_le _) (hψ_le _) (hψ_nn _) (Real.exp_pos _).le
            · refine Eventually.of_forall fun w => ?_
              refine tendsto_const_nhds.congr' ?_
              obtain ⟨M0, hM0⟩ := exists_nat_gt (max (max |w.1| |w.2|) (max |(w - z).1| |(w - z).2|))
              filter_upwards [Filter.eventually_ge_atTop M0] with M hM
              have hM_le : (M0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
              have hw1 : chi2D M w = 1 := hchi2D_one M w
                (by linarith [le_max_left |w.1| |w.2|, le_max_left (max |w.1| |w.2|) (max |(w - z).1| |(w - z).2|)])
                (by linarith [le_max_right |w.1| |w.2|, le_max_left (max |w.1| |w.2|) (max |(w - z).1| |(w - z).2|)])
              have hw2 : chi2D M (w - z) = 1 := hchi2D_one M (w - z)
                (by linarith [le_max_left |(w - z).1| |(w - z).2|, le_max_right (max |w.1| |w.2|) (max |(w - z).1| |(w - z).2|)])
                (by linarith [le_max_right |(w - z).1| |(w - z).2|, le_max_right (max |w.1| |w.2|) (max |(w - z).1| |(w - z).2|)])
              change gB w * gB (w - z) = ψ M w * ψ M (w - z)
              simp [ψ, hw1, hw2]
          simpa [mul_assoc] using hconv_lim.mul_const (k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2)))
      -- Dominated convergence in (x₀, y₀) as M → ∞
      rw [← integral_const_mul]
      have hM_bound_x₀y₀ : ∀ (M : ℕ) (x₀ y₀ : ℝ),
          0 ≤ ρ n (x₀ - a) * ρ n (y₀ - b) *
            ∫ z : ℝ × ℝ, (∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) *
              k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2)) ∧
          ρ n (x₀ - a) * ρ n (y₀ - b) *
            ∫ z : ℝ × ℝ, (∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) *
              k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2)) ≤
            ((B ^ 2 * Real.pi / 4) * K0 * (B ^ 2 * Real.pi)) * (ρ n (x₀ - a) * ρ n (y₀ - b)) := by
        intro M x₀ y₀
        by_cases hρ0 : ρ n (x₀ - a) * ρ n (y₀ - b) = 0
        · rw [hρ0, zero_mul, mul_zero]; exact ⟨le_rfl, le_rfl⟩
        · have hx0m := hρ_supp n (subset_tsupport _ (fun h => hρ0 (mul_eq_zero.mpr (Or.inl h))))
          have hy0m := hρ_supp n (subset_tsupport _ (fun h => hρ0 (mul_eq_zero.mpr (Or.inr h))))
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx0m hy0m
          have hsum_ge : δ0 ≤ x₀ + y₀ := by dsimp [δ0]; linarith [hra, hrb]
          have hxy_pos : 0 < x₀ + y₀ := lt_of_lt_of_le hδ0_pos hsum_ge
          have hψ_nn : ∀ w, 0 ≤ ψ M w := fun w => mul_nonneg (hchi2D_nn M w) (Real.exp_pos _).le
          have hψ_le : ∀ w, ψ M w ≤ gB w := fun w => by
            dsimp [ψ]; calc chi2D M w * gB w ≤ 1 * gB w :=
              mul_le_mul_of_nonneg_right (hchi2D_le1 M w) (Real.exp_pos _).le
              _ = gB w := one_mul _
          have hnn : 0 ≤ ∫ z : ℝ × ℝ, (∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) *
              k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2)) :=
            integral_nonneg fun z => mul_nonneg
              (integral_nonneg fun w => mul_nonneg (hψ_nn _) (hψ_nn _))
              (hk_bdd _ (Real.sqrt_pos.mpr (by positivity))).1
          refine ⟨mul_nonneg (mul_nonneg (hρ_nn n _) (hρ_nn n _)) hnn, ?_⟩
          have hg2_int : Integrable (fun z : ℝ × ℝ => Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2)) volume := by
            have h1D : Integrable (fun t : ℝ => Real.exp (-(1 / B ^ 2) * t ^ 2)) volume :=
              integrable_exp_neg_mul_sq (by positivity)
            exact (h1D.mul_prod h1D).congr (Eventually.of_forall fun z => by
              dsimp only; rw [← Real.exp_add]; congr 1; ring)
          have hg2_val : ∫ z : ℝ × ℝ, Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2) = B ^ 2 * Real.pi := by
            have h1D : ∫ t : ℝ, Real.exp (-(1 / B ^ 2) * t ^ 2) = B * Real.sqrt Real.pi := by
              rw [integral_gaussian (1 / B ^ 2), div_div_eq_mul_div, div_one,
                Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hBpos.le]; ring
            have hfac : (fun z : ℝ × ℝ => Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2)) =
                fun z => Real.exp (-(1 / B ^ 2) * z.1 ^ 2) * Real.exp (-(1 / B ^ 2) * z.2 ^ 2) := by
              funext z; rw [← Real.exp_add]; congr 1; ring
            rw [hfac, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
              integral_prod_mul (f := fun x : ℝ => Real.exp (-(1 / B ^ 2) * x ^ 2))
                (g := fun y : ℝ => Real.exp (-(1 / B ^ 2) * y ^ 2)), h1D]
            have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
            nlinarith
          have hle_z : ∫ z : ℝ × ℝ, (∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) *
              k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2)) ≤
              (B ^ 2 * Real.pi / 4) * K0 * (B ^ 2 * Real.pi) := by
            have hint_lhs : Integrable (fun z : ℝ × ℝ => (∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) *
                k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2))) volume := by
              refine (hg2_int.const_mul ((B ^ 2 * Real.pi / 4) * K0)).mono' ?_ (Eventually.of_forall fun z => ?_)
              · have hψ_m : Measurable (ψ M) := ((hchi2D_cont M).mul
                  (Real.continuous_exp.comp (by fun_prop))).measurable
                have hconv_m : AEStronglyMeasurable (fun z : ℝ × ℝ => ∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) volume :=
                  ((hψ_m.comp measurable_snd).mul (hψ_m.comp (measurable_snd.sub measurable_fst))).aestronglyMeasurable.integral_prod_right'
                exact hconv_m.mul (hk_meas.comp (Real.continuous_sqrt.measurable.comp (by fun_prop))).aestronglyMeasurable
              · have hrad_ge : δ0 ≤ Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2) :=
                  (Real.le_sqrt hδ0_pos.le (by positivity)).mpr (by nlinarith)
                have hrad_pos : 0 < Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2) :=
                  lt_of_lt_of_le hδ0_pos hrad_ge
                have hk_z : k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2)) ≤ K0 := by
                  obtain ⟨_, hle1, hge1⟩ := hk_bdd _ hrad_pos
                  by_cases hr1 : Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2) ≤ 1
                  · exact (hle1 hr1).trans (mul_le_mul_of_nonneg_left
                      ((Real.rpow_le_rpow_of_nonpos hδ0_pos hrad_ge (by norm_num)).trans (le_max_left _ _))
                      hC_pos.le)
                  · have h1 := hge1 (le_of_not_ge hr1)
                    have hdiv : C / Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2) ≤ C * (1 / δ0) := by
                      rw [mul_one_div]; exact div_le_div_of_nonneg_left hC_pos.le hδ0_pos hrad_ge
                    exact h1.trans (hdiv.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le))
                have hconv_le : ∫ w : ℝ × ℝ, ψ M w * ψ M (w - z) ≤
                    (B ^ 2 * Real.pi / 4) * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2) := by
                  rw [← gaussian_autocorr_2D hBpos z]
                  have hgB_cont : Continuous gB := by unfold gB; fun_prop
                  have hψ_cont : Continuous (ψ M) := (hchi2D_cont M).mul hgB_cont
                  have hgB_p : Integrable (fun w : ℝ × ℝ => gB w * gB (w - z)) volume := by
                    refine hgB_int.mono' (hgB_cont.mul (hgB_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
                      (Eventually.of_forall fun w => ?_)
                    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
                    have hle1 : gB (w - z) ≤ 1 :=
                      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg B))
                    calc gB w * gB (w - z) ≤ gB w * 1 := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
                      _ = gB w := mul_one _
                  have hψ_p : Integrable (fun w : ℝ × ℝ => ψ M w * ψ M (w - z)) volume :=
                    hgB_p.mono' (hψ_cont.mul (hψ_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
                      (Eventually.of_forall fun w => by
                        rw [Real.norm_of_nonneg (mul_nonneg (hψ_nn _) (hψ_nn _))]
                        exact mul_le_mul (hψ_le _) (hψ_le _) (hψ_nn _) (Real.exp_pos _).le)
                  exact integral_mono hψ_p hgB_p fun w =>
                    mul_le_mul (hψ_le _) (hψ_le _) (hψ_nn _) (Real.exp_pos _).le
                rw [Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun w => mul_nonneg (hψ_nn _) (hψ_nn _))
                  (hk_bdd _ hrad_pos).1)]
                calc (∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) * k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2))
                    ≤ ((B ^ 2 * Real.pi / 4) * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2)) * K0 :=
                      mul_le_mul hconv_le hk_z (hk_bdd _ hrad_pos).1 (by positivity)
                  _ = B ^ 2 * Real.pi / 4 * K0 * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2) := by ring
            calc ∫ z : ℝ × ℝ, (∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) *
                  k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2))
                ≤ ∫ z : ℝ × ℝ, (B ^ 2 * Real.pi / 4 * K0) * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2) := by
                  refine integral_mono hint_lhs (hg2_int.const_mul _) fun z => ?_
                  have hrad_ge : δ0 ≤ Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2) :=
                    (Real.le_sqrt hδ0_pos.le (by positivity)).mpr (by nlinarith)
                  have hrad_pos : 0 < Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2) :=
                    lt_of_lt_of_le hδ0_pos hrad_ge
                  have hk_z : k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2)) ≤ K0 := by
                    obtain ⟨_, hle1, hge1⟩ := hk_bdd _ hrad_pos
                    by_cases hr1 : Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2) ≤ 1
                    · exact (hle1 hr1).trans (mul_le_mul_of_nonneg_left
                        ((Real.rpow_le_rpow_of_nonpos hδ0_pos hrad_ge (by norm_num)).trans (le_max_left _ _))
                        hC_pos.le)
                    · have h1 := hge1 (le_of_not_ge hr1)
                      have hdiv : C / Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2) ≤ C * (1 / δ0) := by
                        rw [mul_one_div]; exact div_le_div_of_nonneg_left hC_pos.le hδ0_pos hrad_ge
                      exact h1.trans (hdiv.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le))
                  have hconv_le : ∫ w : ℝ × ℝ, ψ M w * ψ M (w - z) ≤
                      (B ^ 2 * Real.pi / 4) * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2) := by
                    rw [← gaussian_autocorr_2D hBpos z]
                    have hgB_cont : Continuous gB := by unfold gB; fun_prop
                    have hψ_cont : Continuous (ψ M) := (hchi2D_cont M).mul hgB_cont
                    have hgB_p : Integrable (fun w : ℝ × ℝ => gB w * gB (w - z)) volume := by
                      refine hgB_int.mono' (hgB_cont.mul (hgB_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
                        (Eventually.of_forall fun w => ?_)
                      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
                      have hle1 : gB (w - z) ≤ 1 :=
                        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg B))
                      calc gB w * gB (w - z) ≤ gB w * 1 := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
                        _ = gB w := mul_one _
                    have hψ_p : Integrable (fun w : ℝ × ℝ => ψ M w * ψ M (w - z)) volume :=
                      hgB_p.mono' (hψ_cont.mul (hψ_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
                        (Eventually.of_forall fun w => by
                          rw [Real.norm_of_nonneg (mul_nonneg (hψ_nn _) (hψ_nn _))]
                          exact mul_le_mul (hψ_le _) (hψ_le _) (hψ_nn _) (Real.exp_pos _).le)
                    exact integral_mono hψ_p hgB_p fun w =>
                      mul_le_mul (hψ_le _) (hψ_le _) (hψ_nn _) (Real.exp_pos _).le
                  calc (∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) * k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2))
                      ≤ ((B ^ 2 * Real.pi / 4) * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2)) * K0 :=
                        mul_le_mul hconv_le hk_z (hk_bdd _ hrad_pos).1 (by positivity)
                    _ = B ^ 2 * Real.pi / 4 * K0 * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2) := by ring
              _ = B ^ 2 * Real.pi / 4 * K0 * ∫ z : ℝ × ℝ, Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / B ^ 2) :=
                  integral_const_mul _ _
              _ = B ^ 2 * Real.pi / 4 * K0 * (B ^ 2 * Real.pi) := by rw [hg2_val]
          calc ρ n (x₀ - a) * ρ n (y₀ - b) *
                ∫ z : ℝ × ℝ, (∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) *
                  k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2))
              ≤ ρ n (x₀ - a) * ρ n (y₀ - b) * (B ^ 2 * Real.pi / 4 * K0 * (B ^ 2 * Real.pi)) :=
                mul_le_mul_of_nonneg_left hle_z (mul_nonneg (hρ_nn n _) (hρ_nn n _))
            _ = B ^ 2 * Real.pi / 4 * K0 * (B ^ 2 * Real.pi) * (ρ n (x₀ - a) * ρ n (y₀ - b)) := by ring
      -- Dominated convergence in x₀ (with inner dominated convergence in y₀)
      let K_tot : ℝ := B ^ 2 * Real.pi / 4 * K0 * (B ^ 2 * Real.pi)
      refine tendsto_integral_of_dominated_convergence (fun x₀ => K_tot * ρ n (x₀ - a)) ?_
        (hρ_int_a.const_mul K_tot) ?_ ?_
      · intro M
        have hψ_m : Measurable (ψ M) := ((hchi2D_cont M).mul
          (Real.continuous_exp.comp (by fun_prop))).measurable
        have hρ_m : Measurable (ρ n) := (bump1D n).continuous_normed.measurable
        have hconv_m : Measurable (fun z : ℝ × ℝ => ∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) :=
          ((hψ_m.comp measurable_snd).mul (hψ_m.comp (measurable_snd.sub measurable_fst))).stronglyMeasurable.integral_prod_right'.measurable
        have h3_m : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
            ρ n (q.1.1 - a) * ρ n (q.1.2 - b) *
              ((∫ w : ℝ × ℝ, ψ M w * ψ M (w - q.2)) *
                k (Real.sqrt ((q.1.1 + q.1.2) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)))) :=
          ((hρ_m.comp (by fun_prop)).mul (hρ_m.comp (by fun_prop))).mul
            ((hconv_m.comp measurable_snd).mul
              (hk_meas.comp (Real.continuous_sqrt.measurable.comp (by fun_prop))))
        have h2_m : Measurable (fun p : ℝ × ℝ =>
            ρ n (p.1 - a) * ρ n (p.2 - b) *
              ∫ z : ℝ × ℝ, (∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) *
                k (Real.sqrt ((p.1 + p.2) ^ 2 + z.1 ^ 2 + z.2 ^ 2))) := by
          have := (h3_m.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (ℝ × ℝ)))).measurable
          convert this using 1
          funext p; exact (integral_const_mul _ _).symm
        exact h2_m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      · intro M
        refine Eventually.of_forall fun x₀ => ?_
        have hnn : 0 ≤ ∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) *
            ∫ z : ℝ × ℝ, (∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) *
              k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2)) :=
          integral_nonneg fun y₀ => (hM_bound_x₀y₀ M x₀ y₀).1
        rw [Real.norm_of_nonneg hnn]
        have hint_y₀ : Integrable (fun y₀ : ℝ => ρ n (x₀ - a) * ρ n (y₀ - b) *
            ∫ z : ℝ × ℝ, (∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) *
              k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2))) volume := by
          refine (hρ_int_b.const_mul (K_tot * ρ n (x₀ - a))).mono' ?_ (Eventually.of_forall fun y₀ => ?_)
          · have hψ_m : Measurable (ψ M) := ((hchi2D_cont M).mul
              (Real.continuous_exp.comp (by fun_prop))).measurable
            have hρ_m : Measurable (ρ n) := (bump1D n).continuous_normed.measurable
            have hconv_m : Measurable (fun z : ℝ × ℝ => ∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) :=
              ((hψ_m.comp measurable_snd).mul (hψ_m.comp (measurable_snd.sub measurable_fst))).stronglyMeasurable.integral_prod_right'.measurable
            have h2_m : Measurable (fun p : ℝ × (ℝ × ℝ) =>
                ρ n (x₀ - a) * ρ n (p.1 - b) *
                  ((∫ w : ℝ × ℝ, ψ M w * ψ M (w - p.2)) *
                    k (Real.sqrt ((x₀ + p.1) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)))) :=
              ((measurable_const.mul (hρ_m.comp (by fun_prop))).mul
                ((hconv_m.comp measurable_snd).mul
                  (hk_meas.comp (Real.continuous_sqrt.measurable.comp (by fun_prop)))))
            exact (h2_m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable).congr
              (Eventually.of_forall fun y₀ => by dsimp only; exact integral_const_mul _ _)
          · rw [Real.norm_of_nonneg (hM_bound_x₀y₀ M x₀ y₀).1]
            exact (hM_bound_x₀y₀ M x₀ y₀).2.trans_eq (by ring)
        calc ∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) *
              ∫ z : ℝ × ℝ, (∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) *
                k (Real.sqrt ((x₀ + y₀) ^ 2 + z.1 ^ 2 + z.2 ^ 2))
            ≤ ∫ y₀ : ℝ, (K_tot * ρ n (x₀ - a)) * ρ n (y₀ - b) :=
              integral_mono hint_y₀ (hρ_int_b.const_mul _) fun y₀ =>
                (hM_bound_x₀y₀ M x₀ y₀).2.trans_eq (by ring)
          _ = K_tot * ρ n (x₀ - a) * ∫ y₀ : ℝ, ρ n (y₀ - b) := integral_const_mul _ _
          _ = K_tot * ρ n (x₀ - a) := by
              rw [integral_sub_right_eq_self (ρ n) b, hρ_int n, mul_one]
      · refine Eventually.of_forall fun x₀ => ?_
        rw [← integral_const_mul]
        refine tendsto_integral_of_dominated_convergence (fun y₀ => K_tot * (ρ n (x₀ - a) * ρ n (y₀ - b)))
          ?_ ((hρ_int_b.const_mul (K_tot * ρ n (x₀ - a))).congr (Eventually.of_forall fun y₀ => by ring)) ?_ ?_
        · intro M
          have hψ_m : Measurable (ψ M) := ((hchi2D_cont M).mul
            (Real.continuous_exp.comp (by fun_prop))).measurable
          have hρ_m : Measurable (ρ n) := (bump1D n).continuous_normed.measurable
          have hconv_m : Measurable (fun z : ℝ × ℝ => ∫ w : ℝ × ℝ, ψ M w * ψ M (w - z)) :=
            ((hψ_m.comp measurable_snd).mul (hψ_m.comp (measurable_snd.sub measurable_fst))).stronglyMeasurable.integral_prod_right'.measurable
          have h2_m : Measurable (fun p : ℝ × (ℝ × ℝ) =>
              ρ n (x₀ - a) * ρ n (p.1 - b) *
                ((∫ w : ℝ × ℝ, ψ M w * ψ M (w - p.2)) *
                  k (Real.sqrt ((x₀ + p.1) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)))) :=
            ((measurable_const.mul (hρ_m.comp (by fun_prop))).mul
              ((hconv_m.comp measurable_snd).mul
                (hk_meas.comp (Real.continuous_sqrt.measurable.comp (by fun_prop)))))
          exact (h2_m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable).congr
            (Eventually.of_forall fun y₀ => by dsimp only; exact integral_const_mul _ _)
        · intro M
          refine Eventually.of_forall fun y₀ => ?_
          rw [Real.norm_of_nonneg (hM_bound_x₀y₀ M x₀ y₀).1]
          exact (hM_bound_x₀y₀ M x₀ y₀).2
        · refine Eventually.of_forall fun y₀ => ?_
          by_cases hρ0 : ρ n (x₀ - a) * ρ n (y₀ - b) = 0
          · simp [hρ0]
          · have hx0m := hρ_supp n (subset_tsupport _ (fun h => hρ0 (mul_eq_zero.mpr (Or.inl h))))
            have hy0m := hρ_supp n (subset_tsupport _ (fun h => hρ0 (mul_eq_zero.mpr (Or.inr h))))
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx0m hy0m
            have hsum_ge : δ0 ≤ x₀ + y₀ := by dsimp [δ0]; linarith [hra, hrb]
            have hlim_c := (hinner_lim x₀ y₀ hsum_ge).const_mul (ρ n (x₀ - a) * ρ n (y₀ - b))
            have hlim_eq : (ρ n (x₀ - a) * ρ n (y₀ - b)) * ((B ^ 2 * Real.pi / 4) * H B (x₀ + y₀)) =
                (B ^ 2 * Real.pi / 4) * (ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀)) := by ring
            rwa [hlim_eq] at hlim_c
    -- Now for each n, apply hRP to P = ξ(f0 n M) - ξ(f1 n M), send M → ∞, then n → ∞!
    have hI_lim : ∀ (a b : ℝ), 0 < a → 0 < b →
        (∀ n : ℕ, 1 / ((n + N0 : ℕ) : ℝ) < a / 2) →
        (∀ n : ℕ, 1 / ((n + N0 : ℕ) : ℝ) < b / 2) →
        Tendsto (fun n : ℕ => ∫ x₀ : ℝ, ∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀))
          atTop (𝓝 (H B (a + b))) := by
      intro a b ha hb hra hrb
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hcont_ab : ContinuousAt (H B) (a + b) :=
        (hH_cont B hB).continuousAt (Ioi_mem_nhds (by linarith))
      rw [Metric.continuousAt_iff] at hcont_ab
      obtain ⟨δ, hδ, hδ_close⟩ := hcont_ab (ε / 2) (by positivity)
      obtain ⟨N1, hN1⟩ := exists_nat_gt (2 / δ)
      refine ⟨N1, fun n hn => ?_⟩
      have hrad_δ : 1 / ((n + N0 : ℕ) : ℝ) < δ / 2 := by
        have hgt : 2 / δ < ((n + N0 : ℕ) : ℝ) := by
          have : (N1 : ℝ) ≤ ((n + N0 : ℕ) : ℝ) := by exact_mod_cast (le_add_right hn)
          linarith
        have hden : (0 : ℝ) < ((n + N0 : ℕ) : ℝ) := lt_trans (by positivity) hgt
        rw [div_lt_iff₀ hden, div_mul_eq_mul_div, one_lt_div (by norm_num : (0 : ℝ) < 2)]
        have h1 := (div_lt_iff₀ hδ).mp hgt
        linarith
      have hρ_int_a : Integrable (fun x₀ : ℝ => ρ n (x₀ - a)) volume :=
        ((bump1D n).continuous_normed.integrable_of_hasCompactSupport
          (bump1D n).hasCompactSupport_normed).comp_sub_right a
      have hρ_int_b : Integrable (fun y₀ : ℝ => ρ n (y₀ - b)) volume :=
        ((bump1D n).continuous_normed.integrable_of_hasCompactSupport
          (bump1D n).hasCompactSupport_normed).comp_sub_right b
      have hconst_eq : H B (a + b) =
          ∫ x₀ : ℝ, ∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b) := by
        have h1 : ∀ x₀ : ℝ, ∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b) =
            ρ n (x₀ - a) * H B (a + b) := fun x₀ => by
          have : (fun y₀ : ℝ => ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b)) =
              fun y₀ => (ρ n (x₀ - a) * H B (a + b)) * ρ n (y₀ - b) := by funext y₀; ring
          rw [this, integral_const_mul, integral_sub_right_eq_self (ρ n) b, hρ_int n, mul_one]
        simp_rw [h1]
        rw [integral_mul_const, integral_sub_right_eq_self (ρ n) a, hρ_int n, one_mul]
      rw [Real.dist_eq, hconst_eq]
      have hdiff_le : ∀ x₀ y₀ : ℝ,
          |ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀) -
            ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b)| ≤
          (ε / 2) * (ρ n (x₀ - a) * ρ n (y₀ - b)) := by
        intro x₀ y₀
        by_cases hρ0 : ρ n (x₀ - a) * ρ n (y₀ - b) = 0
        · rw [hρ0, zero_mul, zero_mul, sub_self, abs_zero, mul_zero]
        · have hx0m := hρ_supp n (subset_tsupport _ (fun h => hρ0 (mul_eq_zero.mpr (Or.inl h))))
          have hy0m := hρ_supp n (subset_tsupport _ (fun h => hρ0 (mul_eq_zero.mpr (Or.inr h))))
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx0m hy0m
          have hdist_xy : dist (x₀ + y₀) (a + b) < δ := by
            rw [Real.dist_eq, show (x₀ + y₀) - (a + b) = (x₀ - a) + (y₀ - b) by ring]
            exact (abs_add_le _ _).trans_lt (by linarith)
          have hclose := hδ_close hdist_xy
          rw [Real.dist_eq] at hclose
          rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (hρ_nn n _) (hρ_nn n _))]
          calc ρ n (x₀ - a) * ρ n (y₀ - b) * |H B (x₀ + y₀) - H B (a + b)|
              ≤ ρ n (x₀ - a) * ρ n (y₀ - b) * (ε / 2) :=
                mul_le_mul_of_nonneg_left hclose.le (mul_nonneg (hρ_nn n _) (hρ_nn n _))
            _ = ε / 2 * (ρ n (x₀ - a) * ρ n (y₀ - b)) := by ring
      have hH_int_y : ∀ x₀ : ℝ,
          Integrable (fun y₀ : ℝ => ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀)) volume := by
        intro x₀
        refine ((hρ_int_b.const_mul ((|H B (a + b)| + ε / 2) * ρ n (x₀ - a))).mono' ?_
          (Eventually.of_forall fun y₀ => ?_))
        · have hsub_meas : AEStronglyMeasurable (fun y₀ : ℝ =>
              ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀)) volume := by
            -- Continuous on {y₀ | x₀ + y₀ > 0} and 0 outside compact support!
            by_cases hx0 : ρ n (x₀ - a) = 0
            · simp only [hx0, zero_mul]; exact aestronglyMeasurable_const
            · have hx0m := hρ_supp n (subset_tsupport _ hx0)
              rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx0m
              have hcont_y : Continuous (fun y₀ : ℝ => ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀)) := by
                rw [continuous_iff_continuousAt]
                intro y₀
                by_cases hy0 : |y₀ - b| < b / 2
                · have hxy_pos : 0 < x₀ + y₀ := by
                    have := abs_le.mp hy0.le
                    have := hra n; linarith
                  have hcH := (hH_cont B hB).continuousAt (Ioi_mem_nhds hxy_pos)
                  have h1 : ContinuousAt (fun y : ℝ => ρ n (x₀ - a) * ρ n (y - b)) y₀ :=
                    continuousAt_const.mul ((bump1D n).continuous_normed.continuousAt.comp
                      (continuousAt_id.sub continuousAt_const))
                  have h2 : ContinuousAt (fun y : ℝ => H B (x₀ + y)) y₀ :=
                    hcH.comp (continuousAt_const.add continuousAt_id)
                  exact h1.mul h2
                · have hzero : (fun y : ℝ => ρ n (x₀ - a) * ρ n (y - b) * H B (x₀ + y)) =ᶠ[𝓝 y₀] 0 := by
                    have hopen : IsOpen (Metric.closedBall (0 : ℝ) (1 / ((n + N0 : ℕ) : ℝ)))ᶜ :=
                      Metric.isClosed_closedBall.isOpen_compl
                    have hy_mem : y₀ - b ∈ (Metric.closedBall (0 : ℝ) (1 / ((n + N0 : ℕ) : ℝ)))ᶜ := by
                      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
                        Real.norm_eq_abs, not_le]
                      have := hrb n; linarith [not_lt.mp hy0]
                    filter_upwards [(continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
                      (hopen.mem_nhds hy_mem)] with y hy
                    have hρy0 : ρ n (y - b) = 0 := by
                      by_contra hne; exact hy (hρ_supp n (subset_tsupport _ hne))
                    simp [hρy0]
                  exact continuousAt_const.congr (hzero.mono fun _ h => h.symm)
              exact hcont_y.aestronglyMeasurable
          exact hsub_meas
        · rw [Real.norm_eq_abs]
          have h1 := hdiff_le x₀ y₀
          have htri := abs_sub_abs_le_abs_sub (ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀))
            (ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b))
          have hB_abs : |ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b)| =
              ρ n (x₀ - a) * ρ n (y₀ - b) * |H B (a + b)| := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hρ_nn n _) (hρ_nn n _))]
          rw [hB_abs] at htri
          linarith
      have hH_int_x : Integrable (fun x₀ : ℝ => ∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀)) volume := by
        refine (hρ_int_a.const_mul (|H B (a + b)| + ε / 2)).mono' ?_ (Eventually.of_forall fun x₀ => ?_)
        · have hH_meas : Measurable (fun t : ℝ => if 0 < t then H B t else 0) := by
            have h1 : Measurable ((Ioi (0 : ℝ)).indicator (H B)) := by
              refine measurable_of_isOpen fun U hU => ?_
              have hpre_open : IsOpen (Ioi (0 : ℝ) ∩ H B ⁻¹' U) :=
                (hH_cont B hB).isOpen_inter_preimage isOpen_Ioi hU
              by_cases h0 : (0 : ℝ) ∈ U
              · have heq : (Ioi (0 : ℝ)).indicator (H B) ⁻¹' U = (Ioi (0 : ℝ) ∩ H B ⁻¹' U) ∪ (Ioi (0 : ℝ))ᶜ := by
                  ext t; by_cases ht : t ∈ Ioi (0 : ℝ)
                  · simp only [mem_preimage, Set.indicator_of_mem ht, mem_union, mem_inter_iff,
                      mem_compl_iff]
                    exact ⟨fun h => Or.inl ⟨ht, h⟩, fun h => h.elim (fun ⟨_, hh⟩ => hh) (fun hnot => absurd ht hnot)⟩
                  · simp only [mem_preimage, Set.indicator_of_notMem ht, mem_union, mem_inter_iff,
                      mem_compl_iff]
                    exact ⟨fun _ => Or.inr ht, fun _ => h0⟩
                rw [heq]; exact hpre_open.measurableSet.union measurableSet_Ioi.compl
              · have heq : (Ioi (0 : ℝ)).indicator (H B) ⁻¹' U = Ioi (0 : ℝ) ∩ H B ⁻¹' U := by
                  ext t; by_cases ht : t ∈ Ioi (0 : ℝ)
                  · simp only [mem_preimage, Set.indicator_of_mem ht, mem_inter_iff]
                    exact ⟨fun h => ⟨ht, h⟩, fun ⟨_, h⟩ => h⟩
                  · simp only [mem_preimage, Set.indicator_of_notMem ht, mem_inter_iff]
                    exact ⟨fun h => absurd h h0, fun ⟨h', _⟩ => absurd h' ht⟩
                rw [heq]; exact hpre_open.measurableSet
            have hEq : (fun t : ℝ => if 0 < t then H B t else 0) = (Ioi (0 : ℝ)).indicator (H B) := by
              funext t; by_cases ht : 0 < t <;> simp [ht]
            rwa [hEq]
          have hρ_m : Measurable (ρ n) := (bump1D n).continuous_normed.measurable
          have h2_m : Measurable (fun p : ℝ × ℝ =>
              ρ n (p.1 - a) * ρ n (p.2 - b) * (if 0 < p.1 + p.2 then H B (p.1 + p.2) else 0)) :=
            ((hρ_m.comp (continuous_fst.sub continuous_const).measurable).mul
              (hρ_m.comp (continuous_snd.sub continuous_const).measurable)).mul
              (hH_meas.comp (continuous_fst.add continuous_snd).measurable)
          refine (h2_m.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).aestronglyMeasurable.congr
            (Eventually.of_forall fun x₀ => ?_)
          refine integral_congr_ae (Eventually.of_forall fun y₀ => ?_)
          by_cases hρ0 : ρ n (x₀ - a) * ρ n (y₀ - b) = 0
          · simp [hρ0]
          · have hx0m := hρ_supp n (subset_tsupport _ (fun h => hρ0 (mul_eq_zero.mpr (Or.inl h))))
            have hy0m := hρ_supp n (subset_tsupport _ (fun h => hρ0 (mul_eq_zero.mpr (Or.inr h))))
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx0m hy0m
            have hpos : 0 < x₀ + y₀ := by have := hra n; have := hrb n; linarith
            simp [hpos]
        · rw [Real.norm_eq_abs]
          have h1 : |∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀)| ≤
              ∫ y₀ : ℝ, |ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀)| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun y₀ : ℝ => ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀))
          have h2 : ∫ y₀ : ℝ, |ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀)| ≤
              ∫ y₀ : ℝ, ((|H B (a + b)| + ε / 2) * ρ n (x₀ - a)) * ρ n (y₀ - b) := by
            refine integral_mono (hH_int_y x₀).abs (hρ_int_b.const_mul _) fun y₀ => ?_
            have hd := hdiff_le x₀ y₀
            have htri := abs_sub_abs_le_abs_sub (ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀))
              (ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b))
            have hB_abs : |ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b)| =
                ρ n (x₀ - a) * ρ n (y₀ - b) * |H B (a + b)| := by
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hρ_nn n _) (hρ_nn n _))]
            rw [hB_abs] at htri
            linarith
          rw [integral_const_mul, integral_sub_right_eq_self (ρ n) b, hρ_int n, mul_one] at h2
          exact h1.trans h2
      have hC_int_x : Integrable (fun x₀ : ℝ => ∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b)) volume := by
        have h1 : ∀ x₀ : ℝ, ∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b) =
            H B (a + b) * ρ n (x₀ - a) := fun x₀ => by
          have : (fun y₀ : ℝ => ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b)) =
              fun y₀ => (H B (a + b) * ρ n (x₀ - a)) * ρ n (y₀ - b) := by funext y₀; ring
          rw [this, integral_const_mul, integral_sub_right_eq_self (ρ n) b, hρ_int n, mul_one]
        simp_rw [h1]
        exact hρ_int_a.const_mul _
      rw [← integral_sub hH_int_x hC_int_x]
      calc |∫ x₀ : ℝ, ((∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀)) -
              (∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b)))|
          ≤ ∫ x₀ : ℝ, |(∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀)) -
              (∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b))| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun x₀ : ℝ => (∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀)) -
                (∫ y₀ : ℝ, ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b)))
        _ ≤ ∫ x₀ : ℝ, (ε / 2) * ρ n (x₀ - a) := by
            refine integral_mono (hH_int_x.sub hC_int_x).abs (hρ_int_a.const_mul _) fun x₀ => ?_
            have hC_y : Integrable (fun y₀ : ℝ => ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b)) volume :=
              (hρ_int_b.const_mul (ρ n (x₀ - a) * H B (a + b))).congr (Eventually.of_forall fun _ => by ring)
            rw [← integral_sub (hH_int_y x₀) hC_y]
            calc |∫ y₀ : ℝ, (ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀) -
                    ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b))|
                ≤ ∫ y₀ : ℝ, |ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀) -
                    ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b)| := by
                  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                    (fun y₀ : ℝ => ρ n (x₀ - a) * ρ n (y₀ - b) * H B (x₀ + y₀) -
                      ρ n (x₀ - a) * ρ n (y₀ - b) * H B (a + b))
              _ ≤ ∫ y₀ : ℝ, (ε / 2 * ρ n (x₀ - a)) * ρ n (y₀ - b) :=
                  integral_mono ((hH_int_y x₀).sub hC_y).abs (hρ_int_b.const_mul _) fun y₀ =>
                    (hdiff_le x₀ y₀).trans_eq (by ring)
              _ = ε / 2 * ρ n (x₀ - a) := by
                  rw [integral_const_mul, integral_sub_right_eq_self (ρ n) b, hρ_int n, mul_one]
        _ = ε / 2 := by
            rw [integral_const_mul, integral_sub_right_eq_self (ρ n) a, hρ_int n, mul_one]
        _ < ε := by linarith
    -- For each n, prove 0 ≤ I(t₀,t₀) + I(t₁,t₁) - I(t₀,t₁) - I(t₁,t₀) via hRP + hcov_pair_lim!
    have hI_nonneg : ∀ n : ℕ,
        0 ≤ (∫ x₀ : ℝ, ∫ y₀ : ℝ, ρ n (x₀ - t₀) * ρ n (y₀ - t₀) * H B (x₀ + y₀)) +
            (∫ x₀ : ℝ, ∫ y₀ : ℝ, ρ n (x₀ - t₁) * ρ n (y₀ - t₁) * H B (x₀ + y₀)) -
            (∫ x₀ : ℝ, ∫ y₀ : ℝ, ρ n (x₀ - t₀) * ρ n (y₀ - t₁) * H B (x₀ + y₀)) -
            (∫ x₀ : ℝ, ∫ y₀ : ℝ, ρ n (x₀ - t₁) * ρ n (y₀ - t₀) * H B (x₀ + y₀)) := by
      intro n
      have hrt0 : 1 / ((n + N0 : ℕ) : ℝ) < t₀ / 2 :=
        lt_trans (hrad_lt n) (by linarith [min_le_left t₀ t₁])
      have hrt1 : 1 / ((n + N0 : ℕ) : ℝ) < t₁ / 2 :=
        lt_trans (hrad_lt n) (by linarith [min_le_right t₀ t₁])
      choose f0 hf0_eq hf0_comp hf0_supp using fun M : ℕ => hf_mk n M t₀ ht₀ hrt0
      choose f1 hf1_eq hf1_comp hf1_supp using fun M : ℕ => hf_mk n M t₁ ht₁ hrt1
      have hRP_M : ∀ M : ℕ,
          0 ≤ fieldCov ν (f0 M) (motionTest (planeReflection 0 e0) (f0 M)) +
              fieldCov ν (f1 M) (motionTest (planeReflection 0 e0) (f1 M)) -
              fieldCov ν (f0 M) (motionTest (planeReflection 0 e0) (f1 M)) -
              fieldCov ν (f1 M) (motionTest (planeReflection 0 e0) (f0 M)) := by
        intro M
        let fdiff : RealTest := f0 M - f1 M
        have hfdiff_comp : HasCompactSupport (fdiff : E3 → ℝ) := (hf0_comp M).sub (hf1_comp M)
        have hfdiff_supp : tsupport (fdiff : E3 → ℝ) ⊆ openHalfSpace 0 e0 :=
          (tsupport_sub (f0 M : E3 → ℝ) (f1 M : E3 → ℝ)).trans
            (Set.union_subset (hf0_supp M) (hf1_supp M))
        let P : FieldPoly :=
          { terms := 1
            coeff := fun _ => 1
            deg := fun _ => 1
            tests := fun _ _ => fdiff }
        have hP_supp : P.SupportedIn (openHalfSpace 0 e0) := fun _ _ => ⟨hfdiff_comp, hfdiff_supp⟩
        have hpos := hRP 0 e0 he0 P hP_supp
        have hcov_diff : ∫ ξ : TemperedField,
              P.eval ξ * (P.transform (planeReflection 0 e0)).eval ξ ∂ν.toMeasure =
            fieldCov ν fdiff (motionTest (planeReflection 0 e0) fdiff) := by
          unfold fieldCov
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          have hP1 : P.eval ξ = ξ fdiff := by
            dsimp only [FieldPoly.eval, P]; simp
          have hP2 : (P.transform (planeReflection 0 e0)).eval ξ =
              ξ (motionTest (planeReflection 0 e0) fdiff) := by
            dsimp only [FieldPoly.eval, FieldPoly.transform, P]; simp
          dsimp only
          rw [hP1, hP2, hmean, hmean, sub_zero, sub_zero]
        rw [hcov_diff] at hpos
        rw [hrep.2 fdiff (motionTest (planeReflection 0 e0) fdiff)] at hpos
        rw [hrep.2 (f0 M), hrep.2 (f1 M), hrep.2 (f0 M), hrep.2 (f1 M)]
        -- Split the spatial double integral (f0 - f1) * (θ f0 - θ f1) into 4 integrals!
        have hint_xy : ∀ (g₁ g₂ : RealTest),
            HasCompactSupport (g₁ : E3 → ℝ) → HasCompactSupport (g₂ : E3 → ℝ) →
            tsupport (g₁ : E3 → ℝ) ⊆ openHalfSpace 0 e0 →
            tsupport (g₂ : E3 → ℝ) ⊆ openHalfSpace 0 e0 →
            (∀ x : E3, x ∈ tsupport (g₁ : E3 → ℝ) → min t₀ t₁ / 2 ≤ x 0) →
            (∀ x : E3, x ∈ tsupport (g₂ : E3 → ℝ) → min t₀ t₁ / 2 ≤ x 0) →
            (∀ x : E3, Integrable (fun y : E3 => g₁ x * motionTest (planeReflection 0 e0) g₂ y * k ‖x - y‖) volume) ∧
            Integrable (fun x : E3 => ∫ y : E3, g₁ x * motionTest (planeReflection 0 e0) g₂ y * k ‖x - y‖) volume := by
          intro g₁ g₂ hg₁_c hg₂_c _ _ hg₁_lo hg₂_lo
          let δ1 : ℝ := min t₀ t₁
          have hδ1_pos : 0 < δ1 := lt_min ht₀ ht₁
          let K1 : ℝ := C * max (δ1 ^ (-(3 / 2 : ℝ))) (1 / δ1)
          have hdist : ∀ x y : E3, g₁ x * motionTest (planeReflection 0 e0) g₂ y ≠ 0 → δ1 ≤ ‖x - y‖ := by
            intro x y hne
            have h1 : g₁ x ≠ 0 := fun h0 => hne (by simp [h0])
            have h2 : g₂ ((planeReflection 0 e0).symm.apply y) ≠ 0 := by
              rw [motionTest_apply] at hne; exact fun h0 => hne (by simp [h0])
            have hx0 := hg₁_lo x (subset_tsupport _ h1)
            have hy0 := hg₂_lo ((planeReflection 0 e0).symm.apply y) (subset_tsupport _ h2)
            have hrefl0 : ((planeReflection 0 e0).symm.apply y) 0 = -(y 0) := by
              rw [planeReflection_symm_eq_apply he0, planeReflection_symm_apply he0]
              have he00 : e0 0 = 1 := by simp [e0]
              have hin : inner ℝ (y - 0) e0 = y 0 := by simp [sub_zero, e0, EuclideanSpace.inner_single_right]
              change y 0 - 2 * inner ℝ (y - 0) e0 * e0 0 = -y 0
              rw [hin, he00]; ring
            rw [hrefl0] at hy0
            calc δ1 ≤ x 0 - y 0 := by dsimp [δ1]; linarith
              _ ≤ |x 0 - y 0| := le_abs_self _
              _ ≤ supNorm (x - y) := le_max_left _ _
              _ ≤ ‖x - y‖ := supNorm_le_norm (x - y)
          have hloc_sub : ∀ x : E3, LocallyIntegrable (fun y : E3 => k ‖x - y‖) volume := by
            intro x y
            obtain ⟨s, hs, hint⟩ := hrep.1 (x - y)
            refine ⟨(fun z => x - z) ⁻¹' s,
              (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds hs, ?_⟩
            exact ((Measure.measurePreserving_sub_left volume x).integrableOn_comp_preimage
              (Homeomorph.subLeft x).measurableEmbedding).mpr hint
          have hint_y : ∀ x : E3, Integrable (fun y : E3 =>
              g₁ x * motionTest (planeReflection 0 e0) g₂ y * k ‖x - y‖) volume := fun x =>
            (hloc_sub x).integrable_smul_left_of_hasCompactSupport
              (continuous_const.mul (motionTest (planeReflection 0 e0) g₂).continuous)
              (motionTest_hasCompactSupport (planeReflection 0 e0) hg₂_c).mul_left
          refine ⟨hint_y, ?_⟩
          have hmeas_x : AEStronglyMeasurable (fun x : E3 =>
              ∫ y : E3, g₁ x * motionTest (planeReflection 0 e0) g₂ y * k ‖x - y‖) volume := by
            have hk_sub : Measurable (fun p : E3 × E3 => k ‖p.1 - p.2‖) :=
              hk_meas.comp (continuous_norm.measurable.comp (continuous_fst.sub continuous_snd).measurable)
            have h2m : Measurable (fun p : E3 × E3 =>
                g₁ p.1 * motionTest (planeReflection 0 e0) g₂ p.2 * k ‖p.1 - p.2‖) :=
              ((g₁.continuous.measurable.comp measurable_fst).mul
                ((motionTest (planeReflection 0 e0) g₂).continuous.measurable.comp measurable_snd)).mul hk_sub
            exact h2m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
          refine (g₁.integrable.abs.const_mul
            (K1 * ∫ y : E3, |motionTest (planeReflection 0 e0) g₂ y|)).mono' hmeas_x
            (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs]
          calc |∫ y : E3, g₁ x * motionTest (planeReflection 0 e0) g₂ y * k ‖x - y‖|
              ≤ ∫ y : E3, |g₁ x * motionTest (planeReflection 0 e0) g₂ y * k ‖x - y‖| := by
                simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (fun y : E3 => g₁ x * motionTest (planeReflection 0 e0) g₂ y * k ‖x - y‖)
            _ ≤ ∫ y : E3, (K1 * |g₁ x|) * |motionTest (planeReflection 0 e0) g₂ y| := by
                refine integral_mono (hint_y x).abs
                  ((motionTest (planeReflection 0 e0) g₂).integrable.abs.const_mul _) fun y => ?_
                by_cases h0 : g₁ x * motionTest (planeReflection 0 e0) g₂ y = 0
                · rw [h0, zero_mul, abs_zero]
                  exact mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (abs_nonneg _)
                · have hge := hdist x y h0
                  have hrpos : 0 < ‖x - y‖ := lt_of_lt_of_le hδ1_pos hge
                  obtain ⟨hnn, hle1, hge1⟩ := hk_bdd ‖x - y‖ hrpos
                  have hk_le : k ‖x - y‖ ≤ K1 := by
                    by_cases hr1 : ‖x - y‖ ≤ 1
                    · exact (hle1 hr1).trans (mul_le_mul_of_nonneg_left
                        ((Real.rpow_le_rpow_of_nonpos hδ1_pos hge (by norm_num)).trans (le_max_left _ _)) hC_pos.le)
                    · have h1 := hge1 (le_of_not_ge hr1)
                      have hdiv : C / ‖x - y‖ ≤ C * (1 / δ1) := by
                        rw [mul_one_div]; exact div_le_div_of_nonneg_left hC_pos.le hδ1_pos hge
                      exact h1.trans (hdiv.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le))
                  rw [abs_mul, abs_mul, abs_of_nonneg hnn]
                  calc |g₁ x| * |motionTest (planeReflection 0 e0) g₂ y| * k ‖x - y‖
                      ≤ |g₁ x| * |motionTest (planeReflection 0 e0) g₂ y| * K1 :=
                        mul_le_mul_of_nonneg_left hk_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                    _ = K1 * |g₁ x| * |motionTest (planeReflection 0 e0) g₂ y| := by ring
            _ = (K1 * ∫ y : E3, |motionTest (planeReflection 0 e0) g₂ y|) * |g₁ x| := by
                rw [integral_const_mul]; ring
        have hf0_lo : ∀ x : E3, x ∈ tsupport (f0 M : E3 → ℝ) → min t₀ t₁ / 2 ≤ x 0 := by
          intro x hx
          have hsub : tsupport (f0 M : E3 → ℝ) ⊆
              {y : E3 | y 0 - t₀ ∈ Metric.closedBall (0 : ℝ) (1 / ((n + N0 : ℕ) : ℝ))} := by
            refine closure_minimal ?_ (Metric.isClosed_closedBall.preimage
              ((EuclideanSpace.proj (0 : Fin 3)).continuous.sub continuous_const))
            intro y hy
            simp only [Function.mem_support, ne_eq, hf0_eq M y, mul_eq_zero, not_or] at hy
            exact hρ_supp n (subset_tsupport _ hy.1)
          have hx0 := hsub hx
          rw [mem_setOf_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx0
          have := hrad_lt n; have := min_le_left t₀ t₁; linarith
        have hf1_lo : ∀ x : E3, x ∈ tsupport (f1 M : E3 → ℝ) → min t₀ t₁ / 2 ≤ x 0 := by
          intro x hx
          have hsub : tsupport (f1 M : E3 → ℝ) ⊆
              {y : E3 | y 0 - t₁ ∈ Metric.closedBall (0 : ℝ) (1 / ((n + N0 : ℕ) : ℝ))} := by
            refine closure_minimal ?_ (Metric.isClosed_closedBall.preimage
              ((EuclideanSpace.proj (0 : Fin 3)).continuous.sub continuous_const))
            intro y hy
            simp only [Function.mem_support, ne_eq, hf1_eq M y, mul_eq_zero, not_or] at hy
            exact hρ_supp n (subset_tsupport _ hy.1)
          have hx0 := hsub hx
          rw [mem_setOf_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx0
          have := hrad_lt n; have := min_le_right t₀ t₁; linarith
        obtain ⟨hy00, hx00⟩ := hint_xy (f0 M) (f0 M) (hf0_comp M) (hf0_comp M) (hf0_supp M) (hf0_supp M) hf0_lo hf0_lo
        obtain ⟨hy11, hx11⟩ := hint_xy (f1 M) (f1 M) (hf1_comp M) (hf1_comp M) (hf1_supp M) (hf1_supp M) hf1_lo hf1_lo
        obtain ⟨hy01, hx01⟩ := hint_xy (f0 M) (f1 M) (hf0_comp M) (hf1_comp M) (hf0_supp M) (hf1_supp M) hf0_lo hf1_lo
        obtain ⟨hy10, hx10⟩ := hint_xy (f1 M) (f0 M) (hf1_comp M) (hf0_comp M) (hf1_supp M) (hf0_supp M) hf1_lo hf0_lo
        have hlin_y : ∀ x : E3,
            (∫ y : E3, fdiff x * motionTest (planeReflection 0 e0) fdiff y * k ‖x - y‖) =
            (∫ y : E3, f0 M x * motionTest (planeReflection 0 e0) (f0 M) y * k ‖x - y‖) +
            (∫ y : E3, f1 M x * motionTest (planeReflection 0 e0) (f1 M) y * k ‖x - y‖) -
            (∫ y : E3, f0 M x * motionTest (planeReflection 0 e0) (f1 M) y * k ‖x - y‖) -
            (∫ y : E3, f1 M x * motionTest (planeReflection 0 e0) (f0 M) y * k ‖x - y‖) := by
          intro x
          have hpt : (fun y : E3 => fdiff x * motionTest (planeReflection 0 e0) fdiff y * k ‖x - y‖) =
              fun y =>
                (f0 M x * motionTest (planeReflection 0 e0) (f0 M) y * k ‖x - y‖ +
                 f1 M x * motionTest (planeReflection 0 e0) (f1 M) y * k ‖x - y‖ -
                 f0 M x * motionTest (planeReflection 0 e0) (f1 M) y * k ‖x - y‖) -
                f1 M x * motionTest (planeReflection 0 e0) (f0 M) y * k ‖x - y‖ := by
            funext y
            have hm : motionTest (planeReflection 0 e0) fdiff y =
                motionTest (planeReflection 0 e0) (f0 M) y -
                motionTest (planeReflection 0 e0) (f1 M) y := by
              dsimp [fdiff]; rw [map_sub]; rfl
            have hf : fdiff x = f0 M x - f1 M x := rfl
            rw [hm, hf]; ring
          have hadd_int : Integrable (fun y : E3 =>
              f0 M x * motionTest (planeReflection 0 e0) (f0 M) y * k ‖x - y‖ +
              f1 M x * motionTest (planeReflection 0 e0) (f1 M) y * k ‖x - y‖) volume :=
            (hy00 x).add (hy11 x)
          have hsub_int : Integrable (fun y : E3 =>
              (f0 M x * motionTest (planeReflection 0 e0) (f0 M) y * k ‖x - y‖ +
               f1 M x * motionTest (planeReflection 0 e0) (f1 M) y * k ‖x - y‖) -
              f0 M x * motionTest (planeReflection 0 e0) (f1 M) y * k ‖x - y‖) volume :=
            hadd_int.sub (hy01 x)
          rw [hpt, integral_sub hsub_int (hy10 x), integral_sub hadd_int (hy01 x),
            integral_add (hy00 x) (hy11 x)]
        have hpos' : 0 ≤ ∫ x : E3,
            ((∫ y : E3, f0 M x * motionTest (planeReflection 0 e0) (f0 M) y * k ‖x - y‖) +
             (∫ y : E3, f1 M x * motionTest (planeReflection 0 e0) (f1 M) y * k ‖x - y‖) -
             (∫ y : E3, f0 M x * motionTest (planeReflection 0 e0) (f1 M) y * k ‖x - y‖) -
             (∫ y : E3, f1 M x * motionTest (planeReflection 0 e0) (f0 M) y * k ‖x - y‖)) := by
          have hpos_k : 0 ≤ ∫ x : E3, ∫ y : E3, fdiff x * motionTest (planeReflection 0 e0) fdiff y * k ‖x - y‖ := hpos
          simp_rw [hlin_y] at hpos_k
          exact hpos_k
        have hx_add : Integrable (fun x : E3 =>
            (∫ y : E3, f0 M x * motionTest (planeReflection 0 e0) (f0 M) y * k ‖x - y‖) +
            (∫ y : E3, f1 M x * motionTest (planeReflection 0 e0) (f1 M) y * k ‖x - y‖)) volume :=
          hx00.add hx11
        have hx_sub : Integrable (fun x : E3 =>
            ((∫ y : E3, f0 M x * motionTest (planeReflection 0 e0) (f0 M) y * k ‖x - y‖) +
             (∫ y : E3, f1 M x * motionTest (planeReflection 0 e0) (f1 M) y * k ‖x - y‖)) -
            (∫ y : E3, f0 M x * motionTest (planeReflection 0 e0) (f1 M) y * k ‖x - y‖)) volume :=
          hx_add.sub hx01
        rw [integral_sub hx_sub hx10, integral_sub hx_add hx01, integral_add hx00 hx11] at hpos'
        exact hpos'
      have h00 := hcov_pair_lim n t₀ t₀ ht₀ ht₀ hrt0 hrt0 f0 f0 hf0_eq hf0_eq
      have h11 := hcov_pair_lim n t₁ t₁ ht₁ ht₁ hrt1 hrt1 f1 f1 hf1_eq hf1_eq
      have h01 := hcov_pair_lim n t₀ t₁ ht₀ ht₁ hrt0 hrt1 f0 f1 hf0_eq hf1_eq
      have h10 := hcov_pair_lim n t₁ t₀ ht₁ ht₀ hrt1 hrt0 f1 f0 hf1_eq hf0_eq
      have hcomb := ((h00.add h11).sub h01).sub h10
      have hge0 := ge_of_tendsto hcomb (Eventually.of_forall hRP_M)
      have hfac_pos : 0 < B ^ 2 * Real.pi / 4 := by positivity
      nlinarith
    have hrt0_all : ∀ n : ℕ, 1 / ((n + N0 : ℕ) : ℝ) < t₀ / 2 := fun n =>
      lt_trans (hrad_lt n) (by linarith [min_le_left t₀ t₁])
    have hrt1_all : ∀ n : ℕ, 1 / ((n + N0 : ℕ) : ℝ) < t₁ / 2 := fun n =>
      lt_trans (hrad_lt n) (by linarith [min_le_right t₀ t₁])
    have hl00 := hI_lim t₀ t₀ ht₀ ht₀ hrt0_all hrt0_all
    have hl11 := hI_lim t₁ t₁ ht₁ ht₁ hrt1_all hrt1_all
    have hl01 := hI_lim t₀ t₁ ht₀ ht₁ hrt0_all hrt1_all
    have hl10 := hI_lim t₁ t₀ ht₁ ht₀ hrt1_all hrt0_all
    have hlim_all := ((hl00.add hl11).sub hl01).sub hl10
    have hge := ge_of_tendsto hlim_all (Eventually.of_forall hI_nonneg)
    have ht00 : t₀ + t₀ = s := by dsimp [t₀]; ring
    have ht11 : t₁ + t₁ = u := by dsimp [t₁]; ring
    have ht01 : t₀ + t₁ = (s + u) / 2 := by dsimp [t₀, t₁]; ring
    have ht10 : t₁ + t₀ = (s + u) / 2 := by dsimp [t₀, t₁]; ring
    rw [ht00, ht11, ht01, ht10] at hge
    linarith
  -- Step 6: ConvexOn + send B → ∞ -> integral monotonicity of u ↦ u * k u
  have hH_conv : ∀ B : ℝ, 1 ≤ B → ConvexOn ℝ (Ioi 0) (H B) :=
    fun B hB => convexOn_Ioi_of_midpoint_continuous (hH_cont B hB) (hH_mid B hB)
  have hint_mono : ∀ t₁ t₂ h : ℝ, 0 < t₁ → t₁ ≤ t₂ → 0 < h →
      ∫ u in Ioo t₂ (t₂ + h), u * k u ≤ ∫ u in Ioo t₁ (t₁ + h), u * k u := by
    intro t₁ t₂ h ht₁ h12 hh
    have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h12
    -- For each B ≥ 1, H B (t₁ + h) - H B t₁ ≤ H B (t₂ + h) - H B t₂
    have hdiff_lim : ∀ t : ℝ, 0 < t →
        Tendsto (fun n : ℕ => H ((n : ℝ) + 1) (t + h) - H ((n : ℝ) + 1) t) atTop
          (𝓝 (-(2 * Real.pi) * ∫ u in Ioo t (t + h), u * k u)) := by
      intro t ht
      -- Rewrite H B (t + h) - H B t as boundary term - interval integral term
      have hdecomp : ∀ n : ℕ,
          let B : ℝ := (n : ℝ) + 1
          H B (t + h) - H B t =
            2 * Real.pi * (Real.exp ((t + h) ^ 2 / B ^ 2) - Real.exp (t ^ 2 / B ^ 2)) *
              (∫ u in Ioi (t + h), u * Real.exp (-(u ^ 2) / B ^ 2) * k u) -
            2 * Real.pi * Real.exp (t ^ 2 / B ^ 2) *
              (∫ u in Ioo t (t + h), u * Real.exp (-(u ^ 2) / B ^ 2) * k u) := by
        intro n
        set B : ℝ := (n : ℝ) + 1
        have hB1 : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have hint_t := hint_H B t hB1 ht
        have hdisj : Disjoint (Ioc t (t + h)) (Ioi (t + h)) :=
          Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 h2
        have hunion : Ioc t (t + h) ∪ Ioi (t + h) = Ioi t := Ioc_union_Ioi_eq_Ioi (by linarith)
        have hsplit := setIntegral_union hdisj measurableSet_Ioi
          (hint_t.mono_set Ioc_subset_Ioi_self) (hint_t.mono_set (Ioi_subset_Ioi (by linarith)))
        rw [hunion] at hsplit
        have hIoc_eq : ∫ u in Ioc t (t + h), u * Real.exp (-(u ^ 2) / B ^ 2) * k u =
            ∫ u in Ioo t (t + h), u * Real.exp (-(u ^ 2) / B ^ 2) * k u :=
          integral_Ioc_eq_integral_Ioo
        rw [hIoc_eq] at hsplit
        dsimp [H]; rw [hsplit]; ring
      simp_rw [hdecomp]
      -- First term → 0 since (e^{(t+h)²/B²} - e^{t²/B²}) = O(1/B²) and I_B(t+h) = O(1 + B)
      have hterm1 : Tendsto (fun n : ℕ =>
          2 * Real.pi * (Real.exp ((t + h) ^ 2 / ((n : ℝ) + 1) ^ 2) -
            Real.exp (t ^ 2 / ((n : ℝ) + 1) ^ 2)) *
            ∫ u in Ioi (t + h), u * Real.exp (-(u ^ 2) / ((n : ℝ) + 1) ^ 2) * k u)
          atTop (𝓝 0) := by
        let K₁ : ℝ := 2 * Real.pi * Real.exp ((t + h) ^ 2) * ((t + h) ^ 2 - t ^ 2) *
          (C * max 1 ((t + h) ^ (-(1 / 2 : ℝ))) * Real.sqrt Real.pi / 2)
        have hbound_n : ∀ n : ℕ,
            ‖2 * Real.pi * (Real.exp ((t + h) ^ 2 / ((n : ℝ) + 1) ^ 2) -
              Real.exp (t ^ 2 / ((n : ℝ) + 1) ^ 2)) *
              ∫ u in Ioi (t + h), u * Real.exp (-(u ^ 2) / ((n : ℝ) + 1) ^ 2) * k u‖ ≤
            K₁ / ((n : ℝ) + 1) := by
          intro n
          set B : ℝ := (n : ℝ) + 1
          have hB1 : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) n]
          have hBpos : 0 < B := by linarith
          have hexp_diff : 0 ≤ Real.exp ((t + h) ^ 2 / B ^ 2) - Real.exp (t ^ 2 / B ^ 2) ∧
              Real.exp ((t + h) ^ 2 / B ^ 2) - Real.exp (t ^ 2 / B ^ 2) ≤
                Real.exp ((t + h) ^ 2) * (((t + h) ^ 2 - t ^ 2) / B ^ 2) := by
            have hle : t ^ 2 / B ^ 2 ≤ (t + h) ^ 2 / B ^ 2 := by
              exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg B)
            have hle1 : (t + h) ^ 2 / B ^ 2 ≤ (t + h) ^ 2 :=
              div_le_self (sq_nonneg _) (by nlinarith)
            refine ⟨sub_nonneg.mpr (Real.exp_le_exp.mpr hle), ?_⟩
            -- By MVT on exp: exp b - exp a ≤ exp b * (b - a) for a ≤ b
            have h1 : Real.exp ((t + h) ^ 2 / B ^ 2) - Real.exp (t ^ 2 / B ^ 2) =
                Real.exp ((t + h) ^ 2 / B ^ 2) * (1 - Real.exp (-(((t + h) ^ 2 - t ^ 2) / B ^ 2))) := by
              rw [mul_sub, mul_one, ← Real.exp_add]
              congr 2; ring
            rw [h1]
            have h2 : 1 - Real.exp (-(((t + h) ^ 2 - t ^ 2) / B ^ 2)) ≤
                ((t + h) ^ 2 - t ^ 2) / B ^ 2 := by
              linarith [Real.add_one_le_exp (-(((t + h) ^ 2 - t ^ 2) / B ^ 2))]
            have h3 : Real.exp ((t + h) ^ 2 / B ^ 2) ≤ Real.exp ((t + h) ^ 2) :=
              Real.exp_le_exp.mpr hle1
            have hnn : 0 ≤ ((t + h) ^ 2 - t ^ 2) / B ^ 2 :=
              div_nonneg (by nlinarith) (sq_nonneg B)
            have hnn2 : 0 ≤ 1 - Real.exp (-(((t + h) ^ 2 - t ^ 2) / B ^ 2)) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
            exact mul_le_mul h3 h2 hnn2 (Real.exp_pos _).le
          have hI_bound : 0 ≤ ∫ u in Ioi (t + h), u * Real.exp (-(u ^ 2) / B ^ 2) * k u ∧
              ∫ u in Ioi (t + h), u * Real.exp (-(u ^ 2) / B ^ 2) * k u ≤
                C * max 1 ((t + h) ^ (-(1 / 2 : ℝ))) * (B * Real.sqrt Real.pi / 2) := by
            have hnn : 0 ≤ ∫ u in Ioi (t + h), u * Real.exp (-(u ^ 2) / B ^ 2) * k u :=
              setIntegral_nonneg measurableSet_Ioi fun u hu => by
                have hu_pos : 0 < u := lt_trans (by linarith) hu
                exact mul_nonneg (mul_nonneg hu_pos.le (Real.exp_pos _).le) (hk_bdd u hu_pos).1
            refine ⟨hnn, ?_⟩
            have hdom_int : IntegrableOn (fun u : ℝ => Real.exp (-(1 / B ^ 2) * u ^ 2)) (Ioi 0) volume :=
              (integrable_exp_neg_mul_sq (by positivity)).integrableOn
            have hIoi_g : ∫ u in Ioi (0 : ℝ), Real.exp (-(1 / B ^ 2) * u ^ 2) =
                B * Real.sqrt Real.pi / 2 := by
              have hfull := integral_gaussian (1 / B ^ 2)
              have heven : ∫ u in Ioi (0 : ℝ), Real.exp (-(1 / B ^ 2) * u ^ 2) =
                  (∫ u : ℝ, Real.exp (-(1 / B ^ 2) * u ^ 2)) / 2 := by
                have hneg : ∫ u in Iio (0 : ℝ), Real.exp (-(1 / B ^ 2) * u ^ 2) =
                    ∫ u in Ioi (0 : ℝ), Real.exp (-(1 / B ^ 2) * u ^ 2) := by
                  have := integral_comp_neg_Ioi (c := (0 : ℝ))
                    (f := fun u : ℝ => Real.exp (-(1 / B ^ 2) * u ^ 2))
                  rw [← integral_Iic_eq_integral_Iio]
                  simpa using this.symm
                have htot : ∫ u : ℝ, Real.exp (-(1 / B ^ 2) * u ^ 2) =
                    (∫ u in Iio (0 : ℝ), Real.exp (-(1 / B ^ 2) * u ^ 2)) +
                    (∫ u in Ioi (0 : ℝ), Real.exp (-(1 / B ^ 2) * u ^ 2)) := by
                  rw [← setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr (le_of_lt h1) h2)
                    measurableSet_Ioi (integrable_exp_neg_mul_sq (by positivity)).integrableOn
                    (integrable_exp_neg_mul_sq (by positivity)).integrableOn]
                  have hae : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] univ := by
                    have : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ))ᶜ = {0} := by
                      ext x; simp [ne_iff_lt_or_gt]
                    rw [ae_eq_univ, this]; simp
                  rw [setIntegral_congr_set hae, setIntegral_univ]
                linarith
              rw [heven, hfull, div_div_eq_mul_div, div_one, Real.sqrt_mul Real.pi_pos.le,
                Real.sqrt_sq hBpos.le]
              ring
            calc ∫ u in Ioi (t + h), u * Real.exp (-(u ^ 2) / B ^ 2) * k u
                ≤ ∫ u in Ioi (t + h),
                    (C * max 1 ((t + h) ^ (-(1 / 2 : ℝ)))) * Real.exp (-(1 / B ^ 2) * u ^ 2) := by
                  refine setIntegral_mono_on (hint_H B (t + h) hB1 (by linarith))
                    ((hdom_int.mono_set (Ioi_subset_Ioi (by linarith))).const_mul _)
                    measurableSet_Ioi fun u hu => ?_
                  have hu_pos : 0 < u := lt_trans (by linarith) hu
                  have h1 := huk_bdd u hu_pos
                  have hpow_le : u ^ (-(1 / 2 : ℝ)) ≤ (t + h) ^ (-(1 / 2 : ℝ)) :=
                    Real.rpow_le_rpow_of_nonpos (by linarith) (le_of_lt hu) (by norm_num)
                  have hexp_eq : -(u ^ 2) / B ^ 2 = -(1 / B ^ 2) * u ^ 2 := by ring
                  rw [hexp_eq]
                  have hmax_le : max 1 (u ^ (-(1 / 2 : ℝ))) ≤ max 1 ((t + h) ^ (-(1 / 2 : ℝ))) :=
                    max_le_max_left 1 hpow_le
                  calc u * Real.exp (-(1 / B ^ 2) * u ^ 2) * k u
                      = (u * k u) * Real.exp (-(1 / B ^ 2) * u ^ 2) := by ring
                    _ ≤ (C * max 1 ((t + h) ^ (-(1 / 2 : ℝ)))) * Real.exp (-(1 / B ^ 2) * u ^ 2) :=
                        mul_le_mul_of_nonneg_right
                          (h1.2.trans (mul_le_mul_of_nonneg_left hmax_le hC_pos.le))
                          (Real.exp_pos _).le
              _ = (C * max 1 ((t + h) ^ (-(1 / 2 : ℝ)))) *
                    ∫ u in Ioi (t + h), Real.exp (-(1 / B ^ 2) * u ^ 2) := integral_const_mul _ _
              _ ≤ (C * max 1 ((t + h) ^ (-(1 / 2 : ℝ)))) *
                    ∫ u in Ioi (0 : ℝ), Real.exp (-(1 / B ^ 2) * u ^ 2) := by
                  refine mul_le_mul_of_nonneg_left
                    (setIntegral_mono_set hdom_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)
                      (Eventually.of_forall (Ioi_subset_Ioi (by linarith))))
                    (by positivity)
              _ = C * max 1 ((t + h) ^ (-(1 / 2 : ℝ))) * (B * Real.sqrt Real.pi / 2) := by rw [hIoi_g]
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hexp_diff.1) hI_bound.1)]
          calc 2 * Real.pi * (Real.exp ((t + h) ^ 2 / B ^ 2) - Real.exp (t ^ 2 / B ^ 2)) *
                ∫ u in Ioi (t + h), u * Real.exp (-(u ^ 2) / B ^ 2) * k u
              ≤ 2 * Real.pi * (Real.exp ((t + h) ^ 2) * (((t + h) ^ 2 - t ^ 2) / B ^ 2)) *
                (C * max 1 ((t + h) ^ (-(1 / 2 : ℝ))) * (B * Real.sqrt Real.pi / 2)) := by
                have hdiff_sq_nn : 0 ≤ (t + h) ^ 2 - t ^ 2 := by nlinarith
                refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_diff.2 (by positivity))
                  hI_bound.2 hI_bound.1 (by positivity)
            _ = K₁ / B := by
                dsimp [K₁]
                have hBne : B ≠ 0 := hBpos.ne'
                field_simp
        refine squeeze_zero_norm hbound_n ?_
        have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K₁
        simpa [div_eq_mul_inv] using h0
      -- Second term → 2π ∫_{Ioo t (t+h)} u * k u
      have hterm2 : Tendsto (fun n : ℕ =>
          2 * Real.pi * Real.exp (t ^ 2 / ((n : ℝ) + 1) ^ 2) *
            ∫ u in Ioo t (t + h), u * Real.exp (-(u ^ 2) / ((n : ℝ) + 1) ^ 2) * k u)
          atTop (𝓝 (2 * Real.pi * ∫ u in Ioo t (t + h), u * k u)) := by
        have hexp_lim : Tendsto (fun n : ℕ => Real.exp (t ^ 2 / ((n : ℝ) + 1) ^ 2)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun n : ℕ => t ^ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
            have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            simpa [div_eq_mul_inv, mul_pow] using (h1.pow 2).const_mul (t ^ 2)
          simpa [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp h0
        have hint_lim : Tendsto (fun n : ℕ =>
            ∫ u in Ioo t (t + h), u * Real.exp (-(u ^ 2) / ((n : ℝ) + 1) ^ 2) * k u)
            atTop (𝓝 (∫ u in Ioo t (t + h), u * k u)) := by
          refine tendsto_integral_of_dominated_convergence
            (fun _ => C * max 1 (t ^ (-(1 / 2 : ℝ)))) ?_ (integrableOn_const (by simp)) ?_ ?_
          · intro n
            have hmeas_k : AEStronglyMeasurable k (volume.restrict (Ioo t (t + h))) :=
              hk_aemeas_Ioi.mono_measure (Measure.restrict_mono (fun u (hu : u ∈ Ioo t (t + h)) => lt_trans ht hu.1) le_rfl)
            exact (continuous_id.mul (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable.mul
              hmeas_k
          · intro n
            refine (ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_
            have hu_pos : 0 < u := lt_trans ht hu.1
            have h1 := huk_bdd u hu_pos
            have hpow_le : u ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos ht (le_of_lt hu.1) (by norm_num)
            have hexp_le1 : Real.exp (-(u ^ 2) / ((n : ℝ) + 1) ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u))
                (sq_nonneg _))
            rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hu_pos.le (Real.exp_pos _).le) (hk_bdd u hu_pos).1)]
            calc u * Real.exp (-(u ^ 2) / ((n : ℝ) + 1) ^ 2) * k u
                = (u * k u) * Real.exp (-(u ^ 2) / ((n : ℝ) + 1) ^ 2) := by ring
              _ ≤ (u * k u) * 1 := mul_le_mul_of_nonneg_left hexp_le1 h1.1
              _ ≤ C * max 1 (t ^ (-(1 / 2 : ℝ))) := by
                  rw [mul_one]
                  exact h1.2.trans (mul_le_mul_of_nonneg_left (max_le_max_left 1 hpow_le) hC_pos.le)
          · refine Eventually.of_forall fun u => ?_
            have h0 : Tendsto (fun n : ℕ => -(u ^ 2) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
              have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
              simpa [div_eq_mul_inv, mul_pow] using (h1.pow 2).const_mul (-(u ^ 2))
            have he : Tendsto (fun n : ℕ => Real.exp (-(u ^ 2) / ((n : ℝ) + 1) ^ 2)) atTop (𝓝 1) := by
              simpa [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp h0
            simpa using (tendsto_const_nhds (x := u).mul he).mul_const (k u)
        simpa using ((tendsto_const_nhds.mul hexp_lim).mul hint_lim)
      simpa using hterm1.sub hterm2
    have hle := le_of_tendsto_of_tendsto (hdiff_lim t₁ ht₁) (hdiff_lim t₂ ht₂)
      (Eventually.of_forall fun n =>
        convexOn_diff_mono (hH_conv ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
          ht₁ h12 hh)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    nlinarith
  -- Step 7: Antitone version φ of u ↦ u * k u on Ioi 0 via Lebesgue differentiation
  let g : ℝ → ℝ := fun u => if 0 < u then u * k u else 0
  have hg_loc : LocallyIntegrable g volume := by
    intro x
    refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    -- Domination by C * (1 + |u|^(-1/2)) on Ioo (x - 1) (x + 1)
    have hmeas_g : AEStronglyMeasurable g (volume.restrict (Ioo (x - 1) (x + 1))) :=
      (Measurable.ite measurableSet_Ioi (measurable_id.mul hk_meas) measurable_const).aestronglyMeasurable
    have hdom_rpow : IntegrableOn (fun u : ℝ => C * (1 + (Ioo (0 : ℝ) 1).indicator (fun v => v ^ (-(1 / 2 : ℝ))) u))
        (Ioo (x - 1) (x + 1)) volume := by
      have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (x - 1) (x + 1)) volume :=
        integrableOn_const (by simp)
      have h2 : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) volume := by
        have hIoc : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Ioc (0 : ℝ) 1) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
        exact hIoc.mono_set Ioo_subset_Ioc_self
      have h3 : Integrable ((Ioo (0 : ℝ) 1).indicator (fun v => v ^ (-(1 / 2 : ℝ)))) volume :=
        (integrable_indicator_iff measurableSet_Ioo).mpr h2
      exact (h1.add h3.integrableOn).const_mul C
    refine hdom_rpow.mono' hmeas_g (Eventually.of_forall fun u => ?_)
    change ‖g u‖ ≤ C * (1 + (Ioo (0 : ℝ) 1).indicator (fun v => v ^ (-(1 / 2 : ℝ))) u)
    dsimp [g]
    split_ifs with hu
    · have h1 := huk_bdd u hu
      rw [abs_of_nonneg h1.1]
      refine h1.2.trans (mul_le_mul_of_nonneg_left ?_ hC_pos.le)
      by_cases hu1 : u < 1
      · rw [Set.indicator_of_mem (⟨hu, hu1⟩ : u ∈ Ioo (0 : ℝ) 1)]
        exact max_le (by linarith [Real.rpow_pos_of_pos hu (-(1 / 2 : ℝ))]) (by linarith)
      · rw [Set.indicator_of_notMem (fun (h : u ∈ Ioo (0 : ℝ) 1) => hu1 h.2), add_zero]
        have hle1 : u ^ (-(1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_gt hu1) (by norm_num)
        exact max_le le_rfl hle1
    · rw [abs_zero]
      refine mul_nonneg hC_pos.le (add_nonneg zero_le_one ?_)
      by_cases hmem : u ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hmem]; exact Real.rpow_nonneg hmem.1.le _
      · rw [Set.indicator_of_notMem hmem]
  let Fn : ℕ → ℝ → ℝ := fun n t =>
    ((n : ℝ) + 1) * ∫ u in Ioo t (t + 1 / ((n : ℝ) + 1)), g u
  let φ : ℝ → ℝ := fun t => Filter.limsup (fun n : ℕ => Fn n t) atTop
  have hFn_bounds : ∀ (n : ℕ) (t : ℝ), 0 < t →
      0 ≤ Fn n t ∧ Fn n t ≤ C * max 1 (t ^ (-(1 / 2 : ℝ))) := by
    intro n t ht
    have hnn : 0 ≤ Fn n t :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun u hu => by
        have hu_pos : 0 < u := lt_trans ht hu.1
        simp [g, hu_pos, (huk_bdd u hu_pos).1])
    refine ⟨hnn, ?_⟩
    have hint_g : IntegrableOn g (Ioo t (t + 1 / ((n : ℝ) + 1))) volume :=
      hg_loc.integrableOn_isCompact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
    have hle : ∫ u in Ioo t (t + 1 / ((n : ℝ) + 1)), g u ≤
        ∫ _u in Ioo t (t + 1 / ((n : ℝ) + 1)), C * max 1 (t ^ (-(1 / 2 : ℝ))) := by
      refine setIntegral_mono_on hint_g (integrableOn_const (by simp)) measurableSet_Ioo fun u hu => ?_
      have hu_pos : 0 < u := lt_trans ht hu.1
      have hgu : g u = u * k u := if_pos hu_pos
      rw [hgu]
      have hpow_le : u ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ht (le_of_lt hu.1) (by norm_num)
      exact (huk_bdd u hu_pos).2.trans (mul_le_mul_of_nonneg_left (max_le_max_left 1 hpow_le) hC_pos.le)
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by rw [add_sub_cancel_left]; positivity), add_sub_cancel_left] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have hcancel : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) * (C * max 1 (t ^ (-(1 / 2 : ℝ))))) =
        C * max 1 (t ^ (-(1 / 2 : ℝ))) := by field_simp
    rwa [hcancel] at hmul
  have hφ_anti : AntitoneOn φ (Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ h12
    have hFn_anti : ∀ n : ℕ, Fn n t₂ ≤ Fn n t₁ := fun n => by
      dsimp [Fn]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have heq1 : ∫ u in Ioo t₁ (t₁ + 1 / ((n : ℝ) + 1)), g u =
          ∫ u in Ioo t₁ (t₁ + 1 / ((n : ℝ) + 1)), u * k u :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu => by
          have : 0 < u := lt_trans ht₁ hu.1; simp [g, this]
      have heq2 : ∫ u in Ioo t₂ (t₂ + 1 / ((n : ℝ) + 1)), g u =
          ∫ u in Ioo t₂ (t₂ + 1 / ((n : ℝ) + 1)), u * k u :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu => by
          have : 0 < u := lt_trans ht₂ hu.1; simp [g, this]
      rw [heq1, heq2]
      exact hint_mono t₁ t₂ (1 / ((n : ℝ) + 1)) ht₁ h12 (by positivity)
    refine Filter.limsup_le_limsup (Eventually.of_forall hFn_anti) ?_ ?_
    · exact isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun n => (hFn_bounds n t₂ ht₂).1)
    · exact isBoundedUnder_of ⟨C * max 1 (t₁ ^ (-(1 / 2 : ℝ))), fun n => (hFn_bounds n t₁ ht₁).2⟩
  have hφ_ae : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), φ t = t * k t := by
    have hld := LocallyIntegrable.ae_hasDerivAt_integral hg_loc
    have hld_Ioi : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, g u) (g t) t :=
      ae_restrict_of_ae (hld.mono fun x hx => hx 0)
    filter_upwards [hld_Ioi, ae_restrict_mem measurableSet_Ioi] with t ht_deriv ht_pos
    have hslope := ht_deriv.tendsto_slope_zero_right
    have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => mem_Ioi.mpr (by positivity)⟩
    have hFn_lim : Tendsto (fun n : ℕ => Fn n t) atTop (𝓝 (g t)) := by
      have hcomp := hslope.comp hseq
      refine hcomp.congr fun n => ?_
      dsimp [Fn]
      have hstep : (∫ u in (0 : ℝ)..(t + 1 / ((n : ℝ) + 1)), g u) - ∫ u in (0 : ℝ)..t, g u =
          ∫ u in Ioo t (t + 1 / ((n : ℝ) + 1)), g u := by
        have hint1 : IntervalIntegrable g volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (mem_Ioi.mp ht_pos).le).mpr
            ((hg_loc.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self)
        have hint2 : IntervalIntegrable g volume t (t + 1 / ((n : ℝ) + 1)) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_add_of_nonneg_right (by positivity))).mpr
            ((hg_loc.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self)
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_cancel_left,
          intervalIntegral.integral_of_le (le_add_of_nonneg_right (by positivity)),
          integral_Ioc_eq_integral_Ioo]
      simp only [Function.comp_apply, smul_eq_mul, inv_div, div_one, hstep]
    have hgt : g t = t * k t := by simp [g, mem_Ioi.mp ht_pos]
    rw [← hgt]
    exact hFn_lim.limsup_eq
  -- Step 8: Cube halving inequality & equality rigidity!
  have hφ_E3 : ∀ᵐ x : E3 ∂volume, x ≠ 0 ∧ φ ‖x‖ = ‖x‖ * k ‖x‖ := by
    have hne0 : ∀ᵐ x : E3 ∂volume, x ≠ (0 : E3) := by rw [ae_iff]; simp
    exact hne0.and (ae_norm_of_ae_Ioi hφ_ae)
  have hφ_E3_half : ∀ᵐ x : E3 ∂volume, φ (‖x‖ / 2) = (‖x‖ / 2) * k (‖x‖ / 2) := by
    open scoped Pointwise in
    have hqmp : QuasiMeasurePreserving (fun x : E3 => (2 : ℝ)⁻¹ • x) volume volume := by
      refine ⟨(continuous_const_smul (2 : ℝ)⁻¹).measurable.aemeasurable,
        Measure.AbsolutelyContinuous.mk fun S hSm hS0 => ?_⟩
      rw [Measure.map_apply (continuous_const_smul (2 : ℝ)⁻¹).measurable hSm]
      have hpre : (fun x : E3 => (2 : ℝ)⁻¹ • x) ⁻¹' S = (2 : ℝ) • S := by
        ext x; constructor
        · intro hx; exact ⟨(2 : ℝ)⁻¹ • x, hx, by dsimp only; rw [smul_smul]; norm_num⟩
        · rintro ⟨y, hy, rfl⟩; simpa [smul_smul] using hy
      rw [hpre, Measure.addHaar_smul, hS0, mul_zero]
    filter_upwards [hqmp.ae hφ_E3] with x ⟨_, hx⟩
    have hnorm : ‖(2 : ℝ)⁻¹ • x‖ = ‖x‖ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), inv_mul_eq_div]
    rwa [hnorm] at hx
  have hpointwise_ae : ∀ᵐ x : E3 ∂volume, k ‖x‖ ≤ (1 / 2 : ℝ) * k (‖x‖ / 2) := by
    filter_upwards [hφ_E3, hφ_E3_half] with x ⟨hx0, h1⟩ h2
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hanti : φ ‖x‖ ≤ φ (‖x‖ / 2) := hφ_anti (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr hnx) (by linarith)
    rw [h1, h2] at hanti
    nlinarith
  -- Change of variables: ∫_{Q_{1/2}} k ‖x‖ = (1/4) ∫_{Q_1} (1/2) k (‖x‖ / 2)
  have hhalve_eq : ∫ x in cube (1 / 2), k ‖x‖ =
      (1 / 4 : ℝ) * ∫ x in cube 1, (1 / 2 : ℝ) * k (‖x‖ / 2) := by
    have hpre : (fun x : E3 => (2 : ℝ)⁻¹ • x) '' cube 1 = cube (1 / 2) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        show supNorm ((2 : ℝ)⁻¹ • x) ≤ 1 / 2
        have hx' : supNorm x ≤ 1 := hx
        unfold supNorm at hx' ⊢
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        have h0 := le_trans (le_max_left _ _) hx'
        have h1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx'
        have h2 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx'
        exact max_le (by linarith) (max_le (by linarith) (by linarith))
      · intro hy
        refine ⟨(2 : ℝ) • y, ?_, by change (2 : ℝ)⁻¹ • ((2 : ℝ) • y) = y; rw [smul_smul]; norm_num⟩
        show supNorm ((2 : ℝ) • y) ≤ 1
        have hy' : supNorm y ≤ 1 / 2 := hy
        unfold supNorm at hy' ⊢
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h0 := le_trans (le_max_left _ _) hy'
        have h1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy'
        have h2 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy'
        exact max_le (by linarith) (max_le (by linarith) (by linarith))
    have hset : ∫ y in cube (1 / 2), k ‖y‖ =
        |(2 : ℝ)⁻¹| ^ Module.finrank ℝ E3 * ∫ x in cube 1, k ‖(2 : ℝ)⁻¹ • x‖ := by
      rw [← integral_indicator (cube_measurableSet (1 / 2))]
      have h1 := Measure.integral_comp_smul (μ := volume)
        (f := fun y : E3 => (cube (1 / 2)).indicator (fun z => k ‖z‖) y) (2 : ℝ)⁻¹
      have hind_eq : (fun x : E3 => (cube (1 / 2)).indicator (fun z => k ‖z‖) ((2 : ℝ)⁻¹ • x)) =
          (cube 1).indicator (fun x => k ‖(2 : ℝ)⁻¹ • x‖) := by
        funext x
        have hiff : (2 : ℝ)⁻¹ • x ∈ cube (1 / 2) ↔ x ∈ cube 1 := by
          rw [← hpre]; exact ⟨fun ⟨z, hz, hzx⟩ => by
            have : z = x := by
              have := congr_arg (fun w => (2 : ℝ) • w) hzx
              simpa [smul_smul] using this
            rwa [← this], fun hx => ⟨x, hx, rfl⟩⟩
        by_cases hx : x ∈ cube 1
        · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
      have hdim : Module.finrank ℝ E3 = 3 := by simp
      rw [hind_eq, integral_indicator (cube_measurableSet 1), smul_eq_mul, hdim] at h1
      rw [hdim]
      norm_num at h1 ⊢
      linarith
    rw [hset, show Module.finrank ℝ E3 = 3 by simp, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
      integral_const_mul]
    have hnorm_half : (fun x : E3 => k ‖(2 : ℝ)⁻¹ • x‖) = fun x => k (‖x‖ / 2) := by
      funext x; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
        inv_mul_eq_div]
    rw [hnorm_half]; ring
  have hk_int_cube1 : IntegrableOn (fun x : E3 => k ‖x‖) (cube 1) volume :=
    hrep.1.integrableOn_isCompact (cube_isCompact 1)
  have hk_half_int_cube1 : IntegrableOn (fun x : E3 => (1 / 2 : ℝ) * k (‖x‖ / 2)) (cube 1) volume := by
    have h1 : IntegrableOn (fun x : E3 => k ‖x‖) (cube (1 / 2)) volume :=
      hrep.1.integrableOn_isCompact (cube_isCompact (1 / 2))
    -- From change of variables: integrableOn on cube (1/2) ↔ integrableOn k (‖x‖/2) on cube 1
    have hsm : Integrable (fun x : E3 => (cube (1 / 2)).indicator (fun y => k ‖y‖) ((2 : ℝ)⁻¹ • x)) volume :=
      ((integrable_indicator_iff (cube_measurableSet (1 / 2))).mpr h1).comp_smul (by norm_num : (2 : ℝ)⁻¹ ≠ 0)
    have hind_eq : (fun x : E3 => (cube (1 / 2)).indicator (fun y => k ‖y‖) ((2 : ℝ)⁻¹ • x)) =
        (cube 1).indicator (fun x => k (‖x‖ / 2)) := by
      funext x
      have hiff : (2 : ℝ)⁻¹ • x ∈ cube (1 / 2) ↔ x ∈ cube 1 := by
        unfold cube supNorm
        simp only [mem_setOf_eq, PiLp.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        constructor <;> intro h
        · have h0 := le_trans (le_max_left _ _) h
          have h1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h
          have h2 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h
          exact max_le (by linarith) (max_le (by linarith) (by linarith))
        · have h0 := le_trans (le_max_left _ _) h
          have h1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h
          have h2 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h
          exact max_le (by linarith) (max_le (by linarith) (by linarith))
      by_cases hx : x ∈ cube 1
      · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx, norm_smul,
          Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), inv_mul_eq_div]
      · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
    rw [hind_eq, integrable_indicator_iff (cube_measurableSet 1)] at hsm
    exact hsm.const_mul (1 / 2 : ℝ)
  have hineq : (1 / 4 : ℝ) ≤ ∫ x in cube (1 / 2), k ‖x‖ := by
    rw [hhalve_eq]
    have hle := setIntegral_mono_ae_restrict hk_int_cube1 hk_half_int_cube1
      (ae_restrict_of_ae hpointwise_ae)
    linarith [hnorm]
  refine ⟨hineq, fun heq => ?_⟩
  -- Equality case: ∫_{Q_1} ((1/2) k(‖x‖/2) - k(‖x‖)) = 0 -> φ(t/2) = φ(t) a.e. on (0, 1)
  have hdiff0 : ∫ x in cube 1, ((1 / 2 : ℝ) * k (‖x‖ / 2) - k ‖x‖) = 0 := by
    rw [integral_sub hk_half_int_cube1 hk_int_cube1, hnorm]
    rw [hhalve_eq] at heq
    linarith
  have hae_diff0 : ∀ᵐ x : E3 ∂(volume.restrict (cube 1)), (1 / 2 : ℝ) * k (‖x‖ / 2) - k ‖x‖ = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_of_ae hpointwise_ae).mono fun x hx => sub_nonneg.mpr hx)
      (hk_half_int_cube1.sub hk_int_cube1)).mp hdiff0
  have hae_ball : ∀ᵐ x : E3 ∂(volume.restrict (Metric.ball (0 : E3) 1)), φ (‖x‖ / 2) = φ ‖x‖ := by
    have hsub : Metric.ball (0 : E3) 1 ⊆ cube 1 :=
      Metric.ball_subset_closedBall.trans (closedBall_subset_cube 1)
    have h1 := ae_mono (Measure.restrict_mono hsub le_rfl) hae_diff0
    filter_upwards [h1, ae_restrict_of_ae hφ_E3, ae_restrict_of_ae hφ_E3_half] with x hx ⟨hx0, hφ1⟩ hφ2
    rw [hφ1, hφ2]
    have hkeq : (1 / 2 : ℝ) * k (‖x‖ / 2) = k ‖x‖ := sub_eq_zero.mp hx
    rw [← hkeq]; ring
  have hae_Ioo : ∀ᵐ t : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)), φ (t / 2) = φ t :=
    ae_Ioo_of_ae_ball_norm hae_ball
  let E_eq : Set ℝ := {r ∈ Ioo (0 : ℝ) 1 | φ (r / 2) = φ r}
  have hE_dense : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ r ∈ E_eq, a < r ∧ r < b := by
    intro a b ha hab hb
    by_contra hnone
    push Not at hnone
    have hsub : Ioo a b ⊆ {t : ℝ | ¬ (φ (t / 2) = φ t)} ∩ Ioo (0 : ℝ) 1 := by
      intro t ⟨hat, htb⟩
      have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha hat, lt_of_lt_of_le htb hb⟩
      refine ⟨fun heq_t => not_lt.mpr (hnone t ⟨ht01, heq_t⟩ hat) htb, ht01⟩
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae_Ioo
    have hvol0 : volume (Ioo a b) = 0 := measure_mono_null hsub hae_Ioo
    rw [Real.volume_Ioo] at hvol0
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol0
  have hφ_const_local : ∀ s t : ℝ, 0 < s → s < t → t < 1 → t < 2 * s → φ s = φ t := by
    intro s t hs hst ht1 ht2s
    obtain ⟨r, ⟨⟨hr0, hr1⟩, hreq⟩, htr, hr2s⟩ := hE_dense t (min 1 (2 * s)) (by linarith)
      (lt_min ht1 ht2s) (min_le_left _ _)
    have hr_lt_2s : r < 2 * s := lt_of_lt_of_le hr2s (min_le_right _ _)
    have h1 : φ r ≤ φ t := hφ_anti (mem_Ioi.mpr (lt_trans hs hst)) (mem_Ioi.mpr hr0) (le_of_lt htr)
    have h2 : φ t ≤ φ s := hφ_anti (mem_Ioi.mpr hs) (mem_Ioi.mpr (lt_trans hs hst)) (le_of_lt hst)
    have h3 : φ s ≤ φ (r / 2) := hφ_anti (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr hs) (by linarith)
    linarith
  have hφ_const : ∀ t : ℝ, 0 < t → t < 1 → φ t = φ (1 / 2) := by
    have hstep : ∀ (m : ℕ) (s t : ℝ), 0 < s → s ≤ t → t < 1 → t < (3 / 2 : ℝ) ^ m * s → φ s = φ t := by
      intro m
      induction m with
      | zero =>
        intro s t hs hst ht1 hlt
        rcases eq_or_lt_of_le hst with rfl | hlt'
        · rfl
        · simp at hlt; linarith
      | succ m ih =>
        intro s t hs hst ht1 hlt
        by_cases h2 : t < 2 * s
        · rcases eq_or_lt_of_le hst with rfl | hlt'
          · rfl
          · exact hφ_const_local s t hs hlt' ht1 h2
        · let s' : ℝ := (3 / 2 : ℝ) * s
          have hs'_lt_t : s' < t := by dsimp [s']; linarith
          have hs'_lt_1 : s' < 1 := lt_trans hs'_lt_t ht1
          have hfirst : φ s = φ s' := hφ_const_local s s' hs (by dsimp [s']; linarith) hs'_lt_1
            (by dsimp [s']; linarith)
          have hrest : φ s' = φ t := ih s' t (by dsimp [s']; linarith) (le_of_lt hs'_lt_t) ht1
            (by dsimp [s']; rw [pow_succ'] at hlt; linarith)
          exact hfirst.trans hrest
    intro t ht0 ht1
    rcases le_total t (1 / 2) with hle | hge
    · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos ht0 (by norm_num : (0 : ℝ) < 1 / 2))
        (by norm_num : (2 / 3 : ℝ) < 1)
      refine hstep m t (1 / 2) ht0 hle (by norm_num) ?_
      have hinv : (2 / 3 : ℝ) ^ m = ((3 / 2 : ℝ) ^ m)⁻¹ := by
        rw [← inv_pow]; congr 1; norm_num
      rw [hinv, lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)] at hm
      have hpow_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ m := by positivity
      have hmul := mul_lt_mul_of_pos_left hm hpow_pos
      rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul] at hmul
      linarith
    · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 2) ht0)
        (by norm_num : (2 / 3 : ℝ) < 1)
      refine (hstep m (1 / 2) t (by norm_num) hge ht1 ?_).symm
      have hinv : (2 / 3 : ℝ) ^ m = ((3 / 2 : ℝ) ^ m)⁻¹ := by
        rw [← inv_pow]; congr 1; norm_num
      rw [hinv, lt_div_iff₀ ht0] at hm
      have hpow_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ m := by positivity
      have hmul := mul_lt_mul_of_pos_left hm hpow_pos
      rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul] at hmul
      linarith
  let a₀ : ℝ := φ (1 / 2)
  have ha₀_pos : 0 < a₀ := by
    by_contra hle
    push Not at hle
    have hφ_nonpos : ∀ t : ℝ, 0 < t → φ t ≤ 0 := by
      intro t ht
      by_cases ht1 : t < 1
      · rw [hφ_const t ht ht1]; exact hle
      · exact (hφ_anti (by norm_num : (0 : ℝ) < 1 / 2) ht (by linarith)).trans hle
    have hk_zero_ae : ∀ᵐ x : E3 ∂volume, k ‖x‖ ≤ 0 := by
      filter_upwards [hφ_E3] with x ⟨hx0, hφx⟩
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have h1 : ‖x‖ * k ‖x‖ ≤ 0 := hφx ▸ hφ_nonpos ‖x‖ hnx
      nlinarith
    have hint_le0 : ∫ x in cube 1, k ‖x‖ ≤ 0 :=
      integral_nonpos_of_ae (ae_restrict_of_ae hk_zero_ae)
    linarith [hnorm]
  refine ⟨a₀, ha₀_pos, ?_⟩
  have hφ_ae_Ioo : ∀ᵐ t : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)), φ t = t * k t :=
    ae_mono (Measure.restrict_mono (fun t (ht : t ∈ Ioo (0 : ℝ) 1) => ht.1) le_rfl) hφ_ae
  filter_upwards [hφ_ae_Ioo, ae_restrict_mem measurableSet_Ioo] with t hφt ⟨ht0, ht1⟩
  have hconst : φ t = a₀ := hφ_const t ht0 ht1
  rw [hconst] at hφt
  field_simp [ht0.ne']
  linarith

end TransverseGaussian

end Phi4Critical.Proofs.Step4Lemma2
end