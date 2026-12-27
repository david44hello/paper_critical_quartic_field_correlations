-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model

/-!
# Passing from the Sobolev torus to local field observables

Periodization avoids discontinuous restriction across the boundary. The real variable
paired with this field in the mass shift is still the square on the full torus.
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Model

open Filter MeasureTheory Set
open scoped Topology BigOperators

variable {k : ℕ}

/-- Compatibility with the atomic mesh field on tests in the central chart. -/
theorem TorusFrame.latticeField_apply (H : TorusFrame k) (n : ℕ)
    (φ : LatSite n (dyadicHalf k) → ℝ) (f : RealTest)
    (hf : tsupport (f : E3 → ℝ) ⊆ cube ((evenSide (dyadicHalf k) : ℝ) / 4)) :
    H.latticeField n φ f = latticeSmear n (dyadicHalf k) f φ := by
  let ev : H.State →+ ℝ := ⟨⟨fun z => z (H.periodize f), rfl⟩, fun _ _ => rfl⟩
  change ev (H.atomic n φ) = _
  unfold TorusFrame.atomic latticeSmear
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ((mesh n) ^ 3 * φ x) * H.point _ (H.periodize f) = _
  rw [H.central n x f hf]
  ring

theorem TorusFrame.latticeField_continuous (H : TorusFrame k) (n : ℕ) :
    Continuous (H.latticeField n) := by
  apply H.periodic.continuous.comp
  unfold TorusFrame.atomic
  fun_prop

namespace Goel287Inputs

variable {S : Phi4Data} (hG : Goel287Inputs S)

/-- A continuous image of a single probability measure on the Polish Sobolev
space is tight. Weak convergence follows by precomposing each test function. -/
theorem torus_mesh_weak_limit (k : ℕ) (hk : hG.k_min ≤ k) (m : ℝ) :
    IsTightMeasureSet {(S.torusLaw k m).toMeasure} ∧
    ∀ Φ : BoundedContinuousFunction TemperedField ℝ,
      Tendsto
        (fun n =>
          ∫ φ, Φ ((hG.frame k).latticeField n φ)
            ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (1 + m + S.B_a n)))
        atTop (𝓝 (∫ ω, Φ ω ∂(S.torusLaw k m).toMeasure)) := by
  rw [hG.periodic_law k m, ProbabilityMeasure.toMeasure_map]
  have hc := (hG.frame k).periodic.continuous
  constructor
  · have ht : IsTightMeasureSet {(hG.rawLaw k m).toMeasure} := isTightMeasureSet_singleton
    simpa only [Set.image_singleton] using ht.map hc
  · intro Φ
    rw [integral_map hc.measurable.aemeasurable Φ.continuous.aestronglyMeasurable]
    exact hG.prop_3_2_torus k hk m (Φ.compContinuous ⟨_, hc⟩)

/-- The finite-dimensional convergence used to transfer lattice moments. -/
theorem mesh_limit_torus (k : ℕ) (hk : hG.k_min ≤ k) (m : ℝ)
    (d : ℕ) (f : Fin d → RealTest)
    (hf : ∀ i, HasCompactSupport (f i : E3 → ℝ) ∧
      tsupport (f i : E3 → ℝ) ⊆ cube ((evenSide (dyadicHalf k) : ℝ) / 4))
    (Φ : BoundedContinuousFunction (Fin d → ℝ) ℝ) :
    Tendsto
      (fun n =>
        ∫ φ, Φ (fun i => latticeSmear n (dyadicHalf k) (f i) φ)
          ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (1 + m + S.B_a n)))
      atTop (𝓝 (∫ ω, Φ (fun i => ω (f i)) ∂(S.torusLaw k m).toMeasure)) := by
  let ev : C(TemperedField, Fin d → ℝ) :=
    ⟨fun ω i => ω (f i), continuous_pi fun i => continuous_eval_const (f i)⟩
  have H := (hG.torus_mesh_weak_limit k hk m).2 (Φ.compContinuous ev)
  have heq (n : ℕ) (φ : LatSite n (dyadicHalf k) → ℝ) :
      ev ((hG.frame k).latticeField n φ) = fun i => latticeSmear n (dyadicHalf k) (f i) φ :=
    funext fun i => (hG.frame k).latticeField_apply n φ (f i) (hf i).2
  simp only [BoundedContinuousFunction.compContinuous_apply, heq] at H
  exact H

end Goel287Inputs
end Phi4Critical.Model
end
