-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model

/-!
# A common observation for continuation in the mass

Keep only the sigma-field of a bounded exterior collar. At every mass the
exterior prediction factors through this observation by the fixed-mass trace
theorem. Testing the exterior equation on the smaller sigma-field therefore
gives exactly the same prediction. The observation itself commutes with rigid
motions, regardless of each trace reader's exceptional set.
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Model

open MeasureTheory Set

namespace Goel287Inputs

variable {S : Phi4Data} (g : Goel287Inputs S)

/-- A field equipped only with the measurable information in the outer collar.
The underlying point is retained to avoid a quotient of the sample space. -/
structure View (D : g.Domain) where
  field : TemperedField

instance viewMeas (D : g.Domain) : MeasurableSpace (g.View D) :=
  (g.chartSigma (g.domChart D)).comap View.field

def observe (D : g.Domain) (ω : TemperedField) : g.View D := ⟨ω⟩

/-- An observed event is local to the collar. -/
theorem observe_event (D : g.Domain) (E : Set (g.View D)) (hE : MeasurableSet E) :
    g.IsChartEvent (g.domChart D) (g.observe D ⁻¹' E) := by
  obtain ⟨A, hA, rfl⟩ := hE
  exact hA

theorem observe_measurable (D : g.Domain) : Measurable (g.observe D) :=
  fun {E} hE => g.chartEvent_measurable _ _ (g.observe_event D E hE)

theorem observe_exterior (D : g.Domain) (E : Set (g.View D)) (hE : MeasurableSet E) :
    g.IsExteriorEvent D (g.observe D ⁻¹' E) :=
  g.collar_exterior D _ (g.observe_event D E hE)

/-- Rigid motion of the observed field, independent of the mass. -/
def carry (D : g.Domain) (T : EuclideanMotion) (s : g.View D) : g.View (g.domTransport T D) :=
  ⟨motionFieldMap T s.field⟩

theorem carry_observe (D : g.Domain) (T : EuclideanMotion) (ω : TemperedField) :
    g.observe (g.domTransport T D) (motionFieldMap T ω) = g.carry D T (g.observe D ω) := rfl

theorem carry_measurable (D : g.Domain) (T : EuclideanMotion) : Measurable (g.carry D T) := by
  rintro E ⟨A, hA, rfl⟩
  have h := g.chartEvent_transport (g.domChart (g.domTransport T D)) T.symm A hA
  rw [g.domChart_transport, g.domTransport_symm] at h
  have hTT : T.symm.symm = T := by
    cases T
    simp [EuclideanMotion.symm]
  rw [hTT] at h
  exact ⟨motionFieldMap T ⁻¹' A, h, rfl⟩

/-- Evaluate the kernel using precisely the trace version for its own mass. -/
def predict (D : g.Domain) (m : ℝ) (s : g.View D) (F : TemperedField → ℝ) : ℝ :=
  g.condKernel D m (g.traceAt D m s.field) F

theorem predict_measurable (D : g.Domain) (m : ℝ) (F : TemperedField → ℝ)
    (hF : g.IsInteriorTest D F) : Measurable (fun s => g.predict D m s F) := by
  have ht : Measurable (fun s : g.View D => g.traceAt D m s.field) := by
    intro E hE
    exact ⟨g.traceAt D m ⁻¹' E, g.traceAt_chart D m hE, rfl⟩
  exact (g.condKernel_measurable D m F hF).comp ht

theorem predict_bounded (D : g.Domain) (m : ℝ) (F : TemperedField → ℝ)
    (hF : g.IsInteriorTest D F) : ∃ M : ℝ, ∀ s, |g.predict D m s F| ≤ M := by
  obtain ⟨M, hM⟩ := g.condKernel_bounded D m F hF
  exact ⟨M, fun _ => hM _⟩

/-- Restrict the fixed-mass conditional equation to the common observation.
In particular, no periodic image of the interior is part of the conditioning. -/
theorem torus_predict (D : g.Domain) (T : EuclideanMotion) (m : ℝ)
    (F : TemperedField → ℝ) (hF : g.IsInteriorTest D F) (E : Set (g.View D))
    (hE : MeasurableSet E) :
    ∫ ω in g.observe D ⁻¹' E, F ω ∂(S.torusLaw (g.domEnclosing D T) m).toMeasure =
      ∫ ω in g.observe D ⁻¹' E, g.predict D m (g.observe D ω) F
        ∂(S.torusLaw (g.domEnclosing D T) m).toMeasure :=
  g.torus_cond_at D T m F hF _ (g.observe_event D E hE)

end Goel287Inputs

theorem PeroniWeberInputs.infVol_predict {S : Phi4Data} {g : Goel287Inputs S}
    (p : PeroniWeberInputs S g) (m : ℝ) (hm : p.m_PW < m)
    (D : g.Domain) (F : TemperedField → ℝ) (hF : g.IsInteriorTest D F)
    (E : Set TemperedField) (hE : g.IsExteriorEvent D E) :
    ∫ ω in E, F ω ∂(p.infVolLaw m).toMeasure =
      ∫ ω in E, g.predict D m (g.observe D ω) F ∂(p.infVolLaw m).toMeasure :=
  p.infVolLaw_cond_at m hm D F hF E hE

end Phi4Critical.Model
end
