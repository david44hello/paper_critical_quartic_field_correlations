-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
public import Phi4Critical.Proofs.WeylLemmaBall
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Three-dimensional harmonic maximum principle, Weyl's lemma, and Coulomb harmonicity

Pure Mathlib 3D PDE foundations for Lemma 3:
1. `maximum_principle_E3`: weak maximum principle on any compact `S ⊆ E3` for `u`
   continuous on `S` and `C²` with `Δ u ≥ 0` on `interior S`.
2. `weyl_lemma_ball_E3`: 3D specialization of Weyl's lemma on balls (from
   `Phi4Critical.Proofs.WeylLemmaBall`), plus gluing to any open set `U ⊆ E3`.
3. `laplacian_inv_norm_eq_zero`: `Δ (fun y : E3 => ‖y‖⁻¹) x = 0` for `x ≠ 0`.
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Proofs.PDE3D

open Filter MeasureTheory Set InnerProductSpace Phi4Critical.Model
open scoped Topology ContDiff BigOperators Laplacian

private theorem second_deriv_nonpos {f : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousAt f a) (hm : IsLocalMax f a) : deriv (deriv f) a ≤ 0 := by
  by_contra! h
  have hn := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have hh : f =ᶠ[𝓝 a] fun _ => f a := by
    filter_upwards [hm, hn] with b hb hb'
    exact le_antisymm hb hb'
  rw [hh.deriv.deriv_eq] at h
  simp at h

private theorem line_hasDerivAt {u : E3 → ℝ} {x : E3} (e : E3) {t : ℝ}
    (hu : DifferentiableAt ℝ u (x + t • e)) :
    HasDerivAt (fun s : ℝ => u (x + s • e)) (fderiv ℝ u (x + t • e) e) t := by
  have hl : HasDerivAt (fun s : ℝ => x + s • e) e t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_add x
  exact hu.hasFDerivAt.comp_hasDerivAt t hl

theorem iteratedFDeriv_two_nonpos_of_local_max {u : E3 → ℝ} {x : E3}
    (hu : ContDiffAt ℝ 2 u x) (hm : IsLocalMax u x) (e : E3) :
    iteratedFDeriv ℝ 2 u x ![e, e] ≤ 0 := by
  let ℓ : ℝ → E3 := fun s => x + s • e
  have he : ℓ 0 = x := by simp [ℓ]
  have hl : ContinuousAt ℓ 0 := by unfold ℓ; fun_prop
  have ht : Tendsto ℓ (𝓝 0) (𝓝 x) := he ▸ hl.tendsto
  have hd : deriv (u ∘ ℓ) =ᶠ[𝓝 0] (fun t => fderiv ℝ u (ℓ t) e) := by
    filter_upwards [ht.eventually (hu.eventually (by simp))] with t h
    exact (line_hasDerivAt (x := x) (t := t) e (h.differentiableAt (by norm_num))).deriv
  have hf := second_deriv_nonpos (hu.continuousAt.comp_of_eq hl he)
    ((show IsLocalMax u (ℓ 0) by rwa [he]).comp_continuous hl)
  rw [hd.deriv_eq] at hf
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd0 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) (x + (0 : ℝ) • e) := by
    simpa only [zero_smul, add_zero] using hfd.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • e) e)
      ((fderiv ℝ (fderiv ℝ u) x e) e) 0 := by
    have hl0 : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • e)) (fderiv ℝ (fderiv ℝ u) x e) 0 :=
      hfd0.comp_hasDerivAt 0 hl0
    exact (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt 0 h1
  rw [hcomp.deriv] at hf
  simpa [iteratedFDeriv_two_apply] using hf

theorem laplacian_nonpos_of_local_max {u : E3 → ℝ} {x : E3}
    (hu : ContDiffAt ℝ 2 u x) (hm : IsLocalMax u x) :
    Δ u x ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 3) ℝ)]
  exact Finset.sum_nonpos fun i _ => iteratedFDeriv_two_nonpos_of_local_max hu hm _

private def normSqE3 (p : E3) : ℝ := ‖p‖ ^ 2

private theorem normSqE3_contDiff : ContDiff ℝ 2 normSqE3 := by
  unfold normSqE3
  have : (fun p : E3 => ‖p‖ ^ 2) = fun p : E3 => inner ℝ p p := by
    funext p; rw [real_inner_self_eq_norm_sq]
  rw [this]
  exact contDiff_id.inner ℝ contDiff_id

private theorem iteratedFDeriv_two_eq_deriv_deriv {u : E3 → ℝ} {x e : E3}
    (hu : ContDiffAt ℝ 2 u x) :
    iteratedFDeriv ℝ 2 u x ![e, e] = deriv (deriv (fun s : ℝ => u (x + s • e))) 0 := by
  let ℓ : ℝ → E3 := fun s => x + s • e
  have he : ℓ 0 = x := by simp [ℓ]
  have hl : ContinuousAt ℓ 0 := by unfold ℓ; fun_prop
  have ht : Tendsto ℓ (𝓝 0) (𝓝 x) := he ▸ hl.tendsto
  have hd : deriv (fun s : ℝ => u (x + s • e)) =ᶠ[𝓝 0] (fun t => fderiv ℝ u (ℓ t) e) := by
    filter_upwards [ht.eventually (hu.eventually (by simp))] with t h
    exact (line_hasDerivAt (x := x) (t := t) e (h.differentiableAt (by norm_num))).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd0 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) (x + (0 : ℝ) • e) := by
    simpa only [zero_smul, add_zero] using hfd.hasFDerivAt
  have hl0 : HasDerivAt ℓ e 0 := by
    simpa only [ℓ, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  have hcomp : HasDerivAt (fun s : ℝ => fderiv ℝ u (ℓ s) e)
      ((fderiv ℝ (fderiv ℝ u) x e) e) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt 0 (hfd0.comp_hasDerivAt 0 hl0)
  rw [hd.deriv_eq, hcomp.deriv, iteratedFDeriv_two_apply]
  rfl

private theorem laplacian_normSqE3 (p : E3) : Δ normSqE3 p = 6 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis normSqE3 (EuclideanSpace.basisFun (Fin 3) ℝ)]
  have hterm : ∀ i : Fin 3,
      iteratedFDeriv ℝ 2 normSqE3 p
        ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i] = 2 := by
    intro i
    let e := EuclideanSpace.basisFun (Fin 3) ℝ i
    rw [iteratedFDeriv_two_eq_deriv_deriv normSqE3_contDiff.contDiffAt]
    have hge : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i
    have hpe : inner ℝ p e = p i := by simp [e, EuclideanSpace.inner_single_right]
    have hEq : (fun s : ℝ => normSqE3 (p + s • e)) =
        fun s : ℝ => ‖p‖ ^ 2 + 2 * p i * s + s ^ 2 := by
      funext s
      simp only [normSqE3]
      rw [norm_add_sq_real, inner_smul_right, hpe, norm_smul, Real.norm_eq_abs, hge, mul_one,
        sq_abs]
      ring
    rw [hEq]
    have hd1 : deriv (fun s : ℝ => ‖p‖ ^ 2 + 2 * p i * s + s ^ 2) = fun s => 2 * p i + 2 * s := by
      funext s
      have h1 : HasDerivAt (fun t : ℝ => ‖p‖ ^ 2 + 2 * p i * t) (2 * p i) s := by
        simpa [mul_one] using ((hasDerivAt_id s).const_mul (2 * p i)).const_add (‖p‖ ^ 2)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      exact (h1.add h2).deriv
    rw [hd1]
    have hB : HasDerivAt (fun s : ℝ => 2 * p i + 2 * s) 2 0 := by
      simpa [mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * p i)
    exact hB.deriv
  simp_rw [hterm]
  norm_num

/-- **3D weak maximum principle** on arbitrary compact sets `S ⊆ E3`: if `u` is continuous on `S`,
`C²` with `Δ u ≥ 0` on `interior S`, and `u ≤ b` on `S \ interior S`, then `u ≤ b` on `S`. -/
theorem maximum_principle_E3 {S : Set E3} {u : E3 → ℝ} (hs : IsCompact S)
    (hc : ContinuousOn u S)
    (hu : ∀ y ∈ interior S, ContDiffAt ℝ 2 u y ∧ 0 ≤ Δ u y)
    {b : ℝ} (hb : ∀ y ∈ S, y ∉ interior S → u y ≤ b)
    {x : E3} (hx : x ∈ S) : u x ≤ b := by
  obtain ⟨B, hB⟩ := hs.bddAbove_image (f := normSqE3)
    normSqE3_contDiff.continuous.continuousOn
  have perturbed (ε : ℝ) (hε : 0 < ε) : u x + ε * normSqE3 x ≤ b + ε * B := by
    let v : E3 → ℝ := u + ε • normSqE3
    have hvc : ContinuousOn v S :=
      hc.add (continuousOn_const.mul normSqE3_contDiff.continuous.continuousOn)
    obtain ⟨y, hy, hmax⟩ := hs.exists_isMaxOn ⟨x, hx⟩ hvc
    have hbd : y ∉ interior S := by
      intro hi
      obtain ⟨hd, hl⟩ := hu y hi
      have hqd : ContDiffAt ℝ 2 (ε • normSqE3) y :=
        contDiffAt_const.smul (normSqE3_contDiff.contDiffAt)
      have hle : Δ (u + ε • normSqE3) y ≤ 0 := laplacian_nonpos_of_local_max (hd.add hqd)
        (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hi))
      have hlap_mul : Δ (ε • normSqE3) y = ε * Δ normSqE3 y := by
        simpa [smul_eq_mul] using laplacian_smul ε normSqE3_contDiff.contDiffAt (x := y)
      rw [hd.laplacian_add hqd, hlap_mul, laplacian_normSqE3] at hle
      linarith
    exact (hmax hx).trans (add_le_add (hb y hy hbd)
      (mul_le_mul_of_nonneg_left (hB (mem_image_of_mem normSqE3 hy)) hε.le))
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [zero_mul, add_zero] using le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := u x)).add (ht.mul_const (normSqE3 x)))
    ((tendsto_const_nhds (x := b)).add (ht.mul_const B))
    (eventually_of_mem self_mem_nhdsWithin perturbed)

/-- **3D Weyl's lemma on balls**: an integrable weakly harmonic function on `ball x₀ r ⊆ E3`
admits a smooth classically harmonic representative agreeing with it a.e. on `ball x₀ (r / 2)`. -/
theorem weyl_lemma_ball_E3 {x₀ : E3} {r : ℝ} (hr : 0 < r) {u : E3 → ℝ}
    (hu : IntegrableOn u (Metric.ball x₀ r) volume)
    (hweak : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Metric.ball x₀ r →
      ∫ y in Metric.ball x₀ r, u y * Δ φ y = 0) :
    ∃ U : E3 → ℝ,
      ContDiff ℝ ∞ U ∧
      (∀ x ∈ Metric.ball x₀ (r / 2), Δ U x = 0) ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (r / 2))), U x = u x :=
  Phi4Critical.Proofs.WeylLemmaBall.exists_smooth_harmonic_rep_ball_of_weak hr hu hweak

/-- Smoothness of `y ↦ ‖y‖⁻¹` away from the origin in `ℝ³`. -/
theorem contDiffAt_inv_norm {x : E3} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : E3 => ‖y‖⁻¹) x := by
  have hpos : 0 < inner ℝ x x := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hEq : (fun y : E3 => ‖y‖⁻¹) = fun y : E3 => (inner ℝ y y) ^ (-(1 / 2 : ℝ)) := by
    funext y
    rw [real_inner_self_eq_norm_sq, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (norm_nonneg _)]
  rw [hEq]
  rw [contDiffAt_infty]
  intro n
  change ContDiffAt ℝ (n : WithTop ℕ∞)
    ((fun t : ℝ => t ^ (-(1 / 2 : ℝ))) ∘ (fun y : E3 => inner ℝ y y)) x
  exact ContDiffAt.comp x
    (Real.contDiffAt_rpow_const (Or.inl hpos.ne'))
    (contDiffAt_id.inner ℝ contDiffAt_id)

/-- **3D Coulomb harmonicity**: `Δ (fun y : E3 => ‖y‖⁻¹) x = 0` for every `x ≠ 0`. -/
theorem laplacian_inv_norm_eq_zero {x : E3} (hx : x ≠ 0) :
    Δ (fun y : E3 => ‖y‖⁻¹) x = 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y : E3 => ‖y‖⁻¹)
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hterm : ∀ i : Fin 3,
      iteratedFDeriv ℝ 2 (fun y : E3 => ‖y‖⁻¹) x
        ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i] =
        3 * (x i) ^ 2 / ‖x‖ ^ 5 - 1 / ‖x‖ ^ 3 := by
    intro i
    let e := EuclideanSpace.basisFun (Fin 3) ℝ i
    have hf : ContDiffAt ℝ 2 (fun y : E3 => ‖y‖⁻¹) x :=
      (contDiffAt_inv_norm hx).of_le (by simp)
    let g : ℝ → ℝ := fun t => ‖x + t • e‖⁻¹
    rw [iteratedFDeriv_two_eq_deriv_deriv hf]
    -- Compute g(t) = (‖x‖² + 2 (x i) t + t²)^(-1/2) explicitly
    have hge : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i
    have hxe : inner ℝ x e = x i := by
      simp [e, EuclideanSpace.inner_single_right]
    have hg_eq : g = fun t : ℝ => (‖x‖ ^ 2 + 2 * x i * t + t ^ 2) ^ (-(1 / 2 : ℝ)) := by
      funext t
      have hsq : ‖x + t • e‖ ^ 2 = ‖x‖ ^ 2 + 2 * x i * t + t ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, hxe, norm_smul, Real.norm_eq_abs, hge, mul_one,
          sq_abs]
        ring
      have hnn : 0 ≤ ‖x‖ ^ 2 + 2 * x i * t + t ^ 2 := hsq ▸ sq_nonneg _
      rw [Real.rpow_neg hnn, ← Real.sqrt_eq_rpow, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    change deriv (deriv g) 0 = _
    rw [hg_eq]
    let q : ℝ → ℝ := fun t => ‖x‖ ^ 2 + 2 * x i * t + t ^ 2
    have hq_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < q t := by
      have hq0 : 0 < q 0 := by simp [q, hnx]
      exact (show Continuous q by unfold q; fun_prop).continuousAt.eventually (Ioi_mem_nhds hq0)
    have hq_deriv : ∀ t : ℝ, HasDerivAt q (2 * x i + 2 * t) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => ‖x‖ ^ 2 + 2 * x i * s) (2 * x i) t := by
        simpa [mul_one] using ((hasDerivAt_id t).const_mul (2 * x i)).const_add (‖x‖ ^ 2)
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact h1.add h2
    have hd1 : deriv (fun t => (q t) ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => -(1 / 2 : ℝ) * (q t) ^ (-(3 / 2 : ℝ)) * (2 * x i + 2 * t)) := by
      filter_upwards [hq_pos] with t hqt
      have h := (hq_deriv t).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hqt.ne')
      have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
      rw [hexp] at h
      exact h.deriv.trans (by ring)
    rw [hd1.deriv_eq]
    have hq0 : q 0 = ‖x‖ ^ 2 := by simp [q]
    have hq0_pos : 0 < q 0 := by rw [hq0]; positivity
    have hA : HasDerivAt (fun t => (q t) ^ (-(3 / 2 : ℝ)))
        (-(3 / 2 : ℝ) * (q 0) ^ (-(5 / 2 : ℝ)) * (2 * x i)) 0 := by
      have h := (hq_deriv 0).rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hq0_pos.ne')
      have hexp : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
      rw [hexp] at h
      exact h.congr_deriv (by ring)
    have hB : HasDerivAt (fun t => 2 * x i + 2 * t) 2 0 := by
      simpa [mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * x i)
    have hprod : HasDerivAt (fun t => -(1 / 2 : ℝ) * (q t) ^ (-(3 / 2 : ℝ)) * (2 * x i + 2 * t))
        ((-(1 / 2 : ℝ) * (-(3 / 2 : ℝ) * (q 0) ^ (-(5 / 2 : ℝ)) * (2 * x i))) * (2 * x i + 2 * 0) +
          (-(1 / 2 : ℝ) * (q 0) ^ (-(3 / 2 : ℝ))) * 2) 0 :=
      (hA.const_mul (-(1 / 2 : ℝ))).mul hB
    rw [hprod.deriv, hq0]
    have hp3 : (‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)) = (‖x‖ ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnx.le]
      norm_num
    have hp5 : (‖x‖ ^ 2) ^ (-(5 / 2 : ℝ)) = (‖x‖ ^ 5)⁻¹ := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnx.le]
      norm_num
    rw [hp3, hp5]
    field_simp
    ring
  simp_rw [hterm]
  have hsum_sq : ∑ i : Fin 3, (x i) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hsum_sq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end Phi4Critical.Proofs.PDE3D
end
