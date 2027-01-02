-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Proofs.Step1Transfer
public import Phi4Critical.Proofs.Minlos
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Compact smooth observations determine Borel laws on the strong Schwartz dual
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Proofs.Determination

open Filter MeasureTheory Set Phi4Critical.Model
open Phi4Critical.Proofs.Analysis3D Phi4Critical.Proofs.Step1Transfer
open scoped Topology BigOperators NNReal BoundedContinuousFunction

/-- `RealTest = SchwartzMap E3 ℝ` is separable (via compactly supported subspaces `S_M`
embedding into countable products of `C(closedBall 0 M, ℝ)`). -/
lemma exists_countable_dense_realTest : ∃ seq : ℕ → RealTest, DenseRange seq := by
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

/-- Agreement on compact sets determines two finite laws when one is tight. -/
lemma eq_of_compact {μ₁ μ₂ : FieldLaw}
    (htight : IsTightMeasureSet {μ₂.toMeasure})
    (hcompact_eq : ∀ K : Set TemperedField, IsCompact K → μ₁.toMeasure K = μ₂.toMeasure K) :
    μ₁ = μ₂ := by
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

private lemma tight_singleton (h : StandardAnalysisInputs) (P : FieldLaw) :
    IsTightMeasureSet {P.toMeasure} := by
  let q : RealTest → ℝ := fun f => ∫ ω, clip (ω f) ∂P.toMeasure
  have hq : ContinuousAt q 0 := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := P.toMeasure)
      (l := 𝓝 (0 : RealTest)) (F := fun f ω => clip (ω f)) (f := fun ω => clip (ω 0))
      (fun _ => 1) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun f =>
        (clip_continuous.comp (continuous_eval_const f)).aestronglyMeasurable
    · refine Eventually.of_forall fun f => Eventually.of_forall fun ω => ?_
      rw [Real.norm_of_nonneg (clip_nonneg _)]
      exact min_le_right _ _
    · exact Eventually.of_forall fun ω => (clip_continuous.comp ω.continuous).continuousAt
  have hq0 : q 0 = 0 := by simp [q, clip]
  have ht := (h.minlos_levy (fun _ : ULift Unit => P) q hq hq0 (fun _ _ => le_rfl)).1
  simpa only [Set.range_const] using ht

/-- Test against a finite list of arbitrary index type, reindexing it by Fin. -/
private lemma agree_finite {P Q : FieldLaw} (h : SameLocalLaw P Q)
    {I : Type} [Fintype I] (f : I → RealTest) (hf : ∀ i, HasCompactSupport (f i : E3 → ℝ))
    (Φ : BoundedContinuousFunction (I → ℝ) ℝ) :
    (∫ ω, Φ (fun i => ω (f i)) ∂P.toMeasure) = ∫ ω, Φ (fun i => ω (f i)) ∂Q.toMeasure := by
  let e := Fintype.equivFin I
  let A : C((Fin (Fintype.card I) → ℝ), I → ℝ) :=
    ⟨fun y i => y (e i), continuous_pi fun i => continuous_apply _⟩
  have hp := h _ (fun j => f (e.symm j)) (fun _ => hf _) (Φ.compContinuous A)
  simpa only [BoundedContinuousFunction.compContinuous_apply, A, ContinuousMap.coe_mk,
    Equiv.symm_apply_apply] using hp

/-- The countable family of all expanding cutoffs of a dense sequence still
separates points. Its joint law is fixed by the finite marginals. -/
theorem eq_of_sameLocalLaw (hStd : StandardAnalysisInputs) {P Q : FieldLaw}
    (h : SameLocalLaw P Q) : P = Q := by
  obtain ⟨seq, hdense⟩ := exists_countable_dense_realTest
  let f (i : ℕ × ℕ) := cutTest i.1 (seq i.2)
  let J (ω : TemperedField) (i : ℕ × ℕ) := ω (f i)
  have hJ : Continuous J := continuous_pi fun i => continuous_eval_const (f i)
  have hinj : Function.Injective J := by
    intro ω ξ he
    ext g
    have hd : Set.EqOn (ω : RealTest → ℝ) (ξ : RealTest → ℝ) (Set.range seq) := by
      rintro _ ⟨i, rfl⟩
      have h1 := (ω.continuous.tendsto _).comp (cutTest_tendsto (seq i))
      have h2 := (ξ.continuous.tendsto _).comp (cutTest_tendsto (seq i))
      exact tendsto_nhds_unique (h1.congr' (Eventually.of_forall fun n => congrFun he (n, i))) h2
    exact hd.closure ω.continuous ξ.continuous (hdense g)
  let family (I : Finset (ℕ × ℕ)) := (P.toMeasure.map J).map I.restrict
  have hp : IsProjectiveLimit (α := fun _ : ℕ × ℕ => ℝ) (P.toMeasure.map J) family := fun _ => rfl
  have hq : IsProjectiveLimit (α := fun _ : ℕ × ℕ => ℝ) (Q.toMeasure.map J) family := by
    intro I
    have hres : Measurable (I.restrict : (ℕ × ℕ → ℝ) → I → ℝ) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply _
    unfold family
    rw [Measure.map_map hres hJ.measurable, Measure.map_map hres hJ.measurable]
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun Φ => ?_
    rw [integral_map (hres.comp hJ.measurable).aemeasurable Φ.continuous.aestronglyMeasurable,
        integral_map (hres.comp hJ.measurable).aemeasurable Φ.continuous.aestronglyMeasurable]
    exact (agree_finite h (fun i : I => f i) (fun _ => cutTest_hasCompactSupport _ _) Φ).symm
  have hm := hp.unique hq
  refine eq_of_compact (tight_singleton hStd Q) fun K hK => ?_
  have hmeas := (hK.image hJ).measurableSet
  have hval := congrArg (fun μ : Measure (ℕ × ℕ → ℝ) => μ (J '' K)) hm
  simpa only [Measure.map_apply hJ.measurable hmeas, Set.preimage_image_eq K hinj] using hval

/-- Uniqueness of a tempered realization is independent of Gibbs uniqueness. -/
theorem critical_unique {S : Phi4Data} (hStd : StandardAnalysisInputs)
    {P Q : FieldLaw} (hp : IsCriticalLaw S P) (hq : IsCriticalLaw S Q) : Q = P :=
  eq_of_sameLocalLaw hStd fun d f hf Φ =>
    tendsto_nhds_unique (hq d f hf Φ) (hp d f hf Φ)

end Phi4Critical.Proofs.Determination
end
