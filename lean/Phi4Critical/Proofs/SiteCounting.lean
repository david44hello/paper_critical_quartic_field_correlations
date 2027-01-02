-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace Phi4Critical.Proofs.SiteCounting

open Phi4Critical.Model MeasureTheory Set Filter

private lemma mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

/-- The integer interval is empty when the radius is negative. -/
private def sites (n : ℕ) (r : ℝ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-⌊r / mesh n⌋) ⌊r / mesh n⌋

private lemma mem_sites (n : ℕ) (r : ℝ) (z : Fin 3 → ℤ) :
    z ∈ sites n r ↔ supNorm (gridPoint n z) ≤ r := by
  have ha := mesh_pos n
  simp only [sites, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
  simp only [Int.le_floor, Int.cast_abs, le_div_iff₀' ha, supNorm, gridPoint, WithLp.ofLp_toLp,
    abs_mul, abs_of_pos ha, max_le_iff]
  constructor
  · exact fun h => ⟨h 0, h 1, h 2⟩
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2

private def cell (n : ℕ) (z : Fin 3 → ℤ) : Set E3 :=
  {x | roundedIndex n x = z}

/-- Half-integer ties go to the upper site, so each cell includes its lower faces. -/
private lemma cell_measure (n : ℕ) (z : Fin 3 → ℤ) :
    MeasurableSet (cell n z) ∧ volume (cell n z) = ENNReal.ofReal ((mesh n) ^ 3) := by
  have ha := mesh_pos n
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  let box : Set (Fin 3 → ℝ) := univ.pi fun i =>
    Ico (((z i : ℝ) - 1 / 2) * mesh n) (((z i : ℝ) + 1 / 2) * mesh n)
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hpre : cell n z = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' box := by
    ext x
    simp only [cell, mem_ofPred_eq, funext_iff, roundedIndex, round_eq_iff, mem_Ico,
      le_div_iff₀ ha, div_lt_iff₀ ha, mem_preimage, box, mem_univ_pi]
  rw [hpre]
  refine ⟨hmp.measurable hbox, ?_⟩
  rw [hmp.measure_preimage hbox.nullMeasurableSet]
  change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) box = _
  rw [Measure.pi_pi]
  have hlen (i : Fin 3) :
      volume (Ico (((z i : ℝ) - 1 / 2) * mesh n) (((z i : ℝ) + 1 / 2) * mesh n)) =
        ENNReal.ofReal (mesh n) := by
    rw [Real.volume_Ico]
    congr 1
    ring
  simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow ha.le]

private lemma siteWindow_eq (n : ℕ) (r : ℝ) :
    siteWindow n r = ⋃ z ∈ sites n r, cell n z := by
  ext x
  simp [siteWindow, cell, mem_sites]

theorem siteWindow_measurable (n : ℕ) (r : ℝ) : MeasurableSet (siteWindow n r) := by
  rw [siteWindow_eq]
  exact (sites n r).measurableSet_biUnion fun z _ => (cell_measure n z).1

/-- Integrating the constant fill on each rounding cell gives the lattice weight. -/
theorem siteSum_eq_integral (n : ℕ) (r : ℝ) (F : (Fin 3 → ℤ) → ℝ) :
    siteSum n r F = ∫ x in siteWindow n r, cellFillInt (mesh n) F x := by
  have hdisj : Set.PairwiseDisjoint (↑(sites n r)) (cell n) := by
    intro z _ w _ hne
    exact Set.disjoint_left.mpr fun x hz hw =>
      hne ((show roundedIndex n x = z from hz).symm.trans hw)
  have hfill (z : Fin 3 → ℤ) : EqOn (cellFillInt (mesh n) F) (fun _ => F z) (cell n z) :=
    fun _ hx => congrArg F hx
  have hint (z : Fin 3 → ℤ) (_ : z ∈ sites n r) :
      IntegrableOn (cellFillInt (mesh n) F) (cell n z) volume := by
    rw [integrableOn_congr_fun (hfill z) (cell_measure n z).1]
    exact integrableOn_const (by rw [(cell_measure n z).2]; exact ENNReal.ofReal_ne_top)
  rw [siteWindow_eq, integral_biUnion_finset (sites n r) (fun z _ => (cell_measure n z).1)
    hdisj hint, siteSum, tsum_eq_sum (s := sites n r), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun z hz => ?_
    rw [ite_eq_left ((mem_sites n r z).mp hz), setIntegral_congr_fun (cell_measure n z).1 (hfill z),
      setIntegral_const, Measure.real_def, (cell_measure n z).2,
      ENNReal.toReal_ofReal (pow_nonneg (mesh_pos n).le 3), smul_eq_mul]
  · exact fun z hz => ite_eq_right (mt (mem_sites n r z).mpr hz)

end Phi4Critical.Proofs.SiteCounting
end
