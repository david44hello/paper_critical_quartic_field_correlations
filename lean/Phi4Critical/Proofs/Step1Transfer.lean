-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
public import Phi4Critical.Proofs.Periodic
public import Phi4Critical.Proofs.Analysis3D
public import Phi4Critical.Proofs.LatticeBasics
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Step 1 (Section 2): Continuum transfer, covariance density `G`, and upper power `3/2 - ξ`

Proves:
1. Passage of smeared moments from `latticeGibbsMeasure` at `b_c(n)` through `T_{2^(k+1), μ_c}`
   to `S.criticalLaw` via `l2_density_convergence`, `HuangInputs.wick_even`, `mesh_limit_torus`,
   and `volume_limit_critical`.
2. Weak `L²` local limit `G` of `S_cell` and `G_a_cell`, giving `RepresentsCovDensity`,
   `A_a(r) → A(r)`, `0 < A(r)`, rough powers `(4)`, `G(x) ≍ A(‖x‖)` a.e., `V_r ≍ A(r)`.
3. Weak lower semicontinuity + outer half-shell contraction `B(R/2) ≤ (1 - c) B(R)` ->
   dyadic iteration for the upper power bound `A(s)/A(R) ≤ C (R/s)^{3/2 - ξ}` (`1 ≤ s ≤ R`).
4. Continuum passage of Wick even-moment domination and paired four-point upper bounds.
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Model

/-- Internal data after the construction of the tempered realization. -/
structure Phi4Setup extends Phi4Data where
  criticalLaw : FieldLaw
  volume_limit_critical : IsCriticalLaw toPhi4Data criticalLaw

instance : Coe Phi4Setup Phi4Data := ⟨Phi4Setup.toPhi4Data⟩

open Filter MeasureTheory
open scoped Topology BigOperators

/-- Pass the Ising moment inequality to the quartic lattice measure using
convergence of both moments in the block approximation. -/
theorem HuangInputs.wick_even {S : Phi4Data} (H : HuangInputs S) :
    ∀ (n halfL : ℕ), 1 ≤ n → ∀ (b : ℝ),
    ∀ (p : ℕ) (h : LatSite n halfL → ℝ), (∀ x, 0 ≤ h x) →
      let μ := latticeGibbsMeasure n halfL S.lam b
      let Z (φ : LatSite n halfL → ℝ) := (mesh n) ^ 3 * ∑ x : LatSite n halfL, h x * φ x
      ∫ φ, (Z φ) ^ (2 * p) ∂μ ≤
        ((Nat.doubleFactorial (2 * p - 1) : ℝ)) * (∫ φ, (Z φ) ^ 2 ∂μ) ^ p := by
  intro n halfL hn b p h hh
  exact le_of_tendsto_of_tendsto
    (H.block_limit n halfL hn b h hh (2*p))
    (tendsto_const_nhds.mul ((H.block_limit n halfL hn b h hh 2).pow p))
    (H.wick_block n halfL hn b p h hh)

end Phi4Critical.Model

namespace Phi4Critical.Proofs.Step1Transfer

open Filter MeasureTheory Set Phi4Critical.Model
open scoped Topology BigOperators

/-- Bundled outputs of Step 1 (Section 2) for downstream steps 2–6. -/
structure Step1Result (S : Phi4Setup) where
  G : E3 → ℝ
  hrep : RepresentsCovDensity S.criticalLaw G
  hmean_zero : ∀ f : RealTest, fieldMean S.criticalLaw f = 0
  hmemLp : ∀ (p : ℕ) (f : RealTest),
    MemLp (fun ω : TemperedField => ω f) p S.criticalLaw.toMeasure
  hA_pos : ∀ r : ℝ, 0 < r → 0 < cubeAverage G r
  hG_nonneg_ae : ∀ᵐ x : E3 ∂volume, 0 ≤ G x
  hA_short : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 → c * r⁻¹ ≤ cubeAverage G r ∧ cubeAverage G r ≤ C * r⁻¹
  hrough : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ s R : ℝ, 0 < s → s ≤ R →
      c * (R / s) ≤ cubeAverage G s / cubeAverage G R ∧
      cubeAverage G s / cubeAverage G R ≤ C * (R / s) ^ ((3 : ℝ) / 2)
  hG_comp : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᵐ x : E3 ∂volume, c * cubeAverage G ‖x‖ ≤ G x ∧ G x ≤ C * cubeAverage G ‖x‖
  hV_comp : ∀ fStar : RealTest, IsProfile fStar →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (r : ℝ) (hr : 0 < r),
        c * cubeAverage G r ≤ fieldVar S.criticalLaw (dilateTest r hr fStar) ∧
        fieldVar S.criticalLaw (dilateTest r hr fStar) ≤ C * cubeAverage G r
  hupper_power : ∃ xi C : ℝ, 0 < xi ∧ 0 < C ∧
    ∀ s R : ℝ, 1 ≤ s → s ≤ R →
      cubeAverage G s / cubeAverage G R ≤ C * (R / s) ^ ((3 : ℝ) / 2 - xi)
  hwick_cont : ∀ (p : ℕ) (f : RealTest), (∀ x : E3, 0 ≤ f x) →
    ∫ ω : TemperedField, (ω f) ^ (2 * p) ∂S.criticalLaw.toMeasure ≤
      (Nat.doubleFactorial (2 * p - 1) : ℝ) * (fieldVar S.criticalLaw f) ^ p
  hpaired_upper_cont : ∀ f₁ f₂ f₃ f₄ : RealTest,
    (∀ x, 0 ≤ f₁ x) → (∀ x, 0 ≤ f₂ x) → (∀ x, 0 ≤ f₃ x) → (∀ x, 0 ≤ f₄ x) →
    let D := (-1 / 2 : ℝ) * fieldFourthCumulant S.criticalLaw f₁ f₂ f₃ f₄
    0 ≤ D ∧
    D ≤ fieldCov S.criticalLaw f₁ f₂ * fieldCov S.criticalLaw f₃ f₄ ∧
    D ≤ fieldCov S.criticalLaw f₁ f₃ * fieldCov S.criticalLaw f₂ f₄ ∧
    D ≤ fieldCov S.criticalLaw f₁ f₄ * fieldCov S.criticalLaw f₂ f₃
  /-- Sequential passage of smeared lattice observables at `b_c(n)` to `S.criticalLaw`:
  for any finite collection of compactly supported smooth tests, there is a dyadic sequence
  `(k_j, n_j)` along which all polynomial moments and `A_a(r)` converge. -/
  hlattice_diag :
    ∃ (k_seq n_seq : ℕ → ℕ),
      Tendsto k_seq atTop atTop ∧
      Tendsto n_seq atTop atTop ∧
      (∀ j, 1 ≤ n_seq j) ∧
      (∀ r : ℝ, 0 < r → Tendsto (fun j => S.A_a (n_seq j) r) atTop (𝓝 (cubeAverage G r))) ∧
      (∀ (P : FieldPoly), (∀ k j, HasCompactSupport (P.tests k j : E3 → ℝ)) →
        Tendsto
          (fun m =>
            let hL := dyadicHalf (k_seq m)
            let evalLat (φ : LatSite (n_seq m) hL → ℝ) : ℝ :=
              ∑ k : Fin P.terms, P.coeff k *
                ∏ j : Fin (P.deg k), latticeSmear (n_seq m) hL (P.tests k j) φ
            ∫ φ, evalLat φ ∂(latticeGibbsMeasure (n_seq m) hL S.lam (S.b_c (n_seq m))))
          atTop (𝓝 (∫ ω, P.eval ω ∂S.criticalLaw.toMeasure)))

/-- Pure dyadic iteration lemma for the upper power bound: if `B(R) ≍ R³ A(R)²` for `R ≥ 1`,
`B(R/2) ≤ (1 - c) B(R)` for `R ≥ 2` (`0 < c < 1`), and rough bounds hold on bounded ratios,
then `A(s)/A(R) ≤ C (R/s)^{3/2 - ξ}` for all `1 ≤ s ≤ R`. -/
theorem dyadic_upper_power
    {A B : ℝ → ℝ} {c_B C_B c_cont C_r : ℝ}
    (hcB : 0 < c_B) (hCB : 0 < C_B) (hc0 : 0 < c_cont) (hc1 : c_cont < 1) (hCr : 0 < C_r)
    (hA_pos : ∀ R : ℝ, 1 ≤ R → 0 < A R)
    (hB_comp : ∀ R : ℝ, 1 ≤ R → c_B * R ^ 3 * (A R) ^ 2 ≤ B R ∧ B R ≤ C_B * R ^ 3 * (A R) ^ 2)
    (hB_contract : ∀ R : ℝ, 2 ≤ R → B (R / 2) ≤ (1 - c_cont) * B R)
    (hrough_up : ∀ s R : ℝ, 1 ≤ s → s ≤ R → A s / A R ≤ C_r * (R / s) ^ ((3 : ℝ) / 2)) :
    ∃ xi C : ℝ, 0 < xi ∧ 0 < C ∧
      ∀ s R : ℝ, 1 ≤ s → s ≤ R → A s / A R ≤ C * (R / s) ^ ((3 : ℝ) / 2 - xi) := by
  have h1mc : 0 < 1 - c_cont := by linarith
  have h1mc_lt1 : 1 - c_cont < 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_neg : Real.log (1 - c_cont) < 0 := Real.log_neg h1mc h1mc_lt1
  let xi : ℝ := -Real.log (1 - c_cont) / (2 * Real.log 2)
  have hxi : 0 < xi := div_pos (by linarith) (by positivity)
  have h2pow : (2 : ℝ) ^ (-2 * xi) = 1 - c_cont := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : Real.log 2 * (-2 * xi) = Real.log (1 - c_cont) := by
      dsimp [xi]; field_simp
    rw [this, Real.exp_log h1mc]
  -- Induction on k halving steps: for R ≥ 2^k, B(R / 2^k) ≤ (1 - c_cont)^k * B(R)
  have hB_iter : ∀ k : ℕ, ∀ R : ℝ, (2 : ℝ) ^ k ≤ R →
      B (R / (2 : ℝ) ^ k) ≤ (1 - c_cont) ^ k * B R := by
    intro k
    induction k with
    | zero => intro R _; simp
    | succ k ih =>
      intro R hR
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hR2 : 2 ≤ R := by rw [pow_succ] at hR; nlinarith
      have hRhalf : (2 : ℝ) ^ k ≤ R / 2 := by rw [pow_succ] at hR; linarith
      have h1 := ih (R / 2) hRhalf
      have h2 := hB_contract R hR2
      have hdiv : R / 2 / (2 : ℝ) ^ k = R / (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      rw [hdiv] at h1
      calc B (R / (2 : ℝ) ^ (k + 1))
          ≤ (1 - c_cont) ^ k * B (R / 2) := h1
        _ ≤ (1 - c_cont) ^ k * ((1 - c_cont) * B R) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg h1mc.le k)
        _ = (1 - c_cont) ^ (k + 1) * B R := by rw [pow_succ]; ring
  -- Convert B_iter to A ratio bound on exact powers of 2
  let M₀ : ℝ := Real.sqrt (C_B / c_B)
  have hM₀ : 0 < M₀ := Real.sqrt_pos.mpr (div_pos hCB hcB)
  have hA_iter : ∀ k : ℕ, ∀ R : ℝ, (2 : ℝ) ^ k ≤ R →
      A (R / (2 : ℝ) ^ k) / A R ≤ M₀ * ((2 : ℝ) ^ k) ^ ((3 : ℝ) / 2 - xi) := by
    intro k R hR
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hR1 : 1 ≤ R := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hR
    have hR2k1 : 1 ≤ R / (2 : ℝ) ^ k := (one_le_div h2k_pos).mpr hR
    have hAR : 0 < A R := hA_pos R hR1
    have hARk : 0 < A (R / (2 : ℝ) ^ k) := hA_pos (R / (2 : ℝ) ^ k) hR2k1
    have hlo := (hB_comp (R / (2 : ℝ) ^ k) hR2k1).1
    have hhi := (hB_comp R hR1).2
    have hit := hB_iter k R hR
    have hchain : c_B * (R / (2 : ℝ) ^ k) ^ 3 * (A (R / (2 : ℝ) ^ k)) ^ 2 ≤
        (1 - c_cont) ^ k * (C_B * R ^ 3 * (A R) ^ 2) :=
      hlo.trans (hit.trans (mul_le_mul_of_nonneg_left hhi (pow_nonneg h1mc.le k)))
    have hRpos : 0 < R := by linarith
    have hsq_le : (A (R / (2 : ℝ) ^ k) / A R) ^ 2 ≤
        (C_B / c_B) * (((2 : ℝ) ^ k) ^ ((3 : ℝ) / 2 - xi)) ^ 2 := by
      have hpow_sq : (((2 : ℝ) ^ k) ^ ((3 : ℝ) / 2 - xi)) ^ 2 =
          ((2 : ℝ) ^ k) ^ 3 * (1 - c_cont) ^ k := by
        rw [← Real.rpow_natCast (((2 : ℝ) ^ k) ^ ((3 : ℝ) / 2 - xi)) 2,
          ← Real.rpow_mul h2k_pos.le]
        have hexp : ((3 : ℝ) / 2 - xi) * (2 : ℕ) = (3 : ℝ) + (-2 * xi) := by push_cast; ring
        rw [hexp, Real.rpow_add h2k_pos, Real.rpow_ofNat, ← h2pow]
        congr 1
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm (k : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      rw [hpow_sq]
      have h1 : (A (R / (2 : ℝ) ^ k)) ^ 2 ≤
          (C_B / c_B) * ((2 : ℝ) ^ k) ^ 3 * (1 - c_cont) ^ k * (A R) ^ 2 := by
        have hpos_den : 0 < c_B * (R / (2 : ℝ) ^ k) ^ 3 := by positivity
        have hdiv := (le_div_iff₀' hpos_den).mpr hchain
        refine hdiv.trans_eq ?_
        field_simp
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hAR)]
      linarith
    have hrhs_nn : 0 ≤ M₀ * ((2 : ℝ) ^ k) ^ ((3 : ℝ) / 2 - xi) := by positivity
    have hsq_rhs : (M₀ * ((2 : ℝ) ^ k) ^ ((3 : ℝ) / 2 - xi)) ^ 2 =
        (C_B / c_B) * (((2 : ℝ) ^ k) ^ ((3 : ℝ) / 2 - xi)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_pos hCB hcB).le]
    rw [← hsq_rhs] at hsq_le
    exact (sq_le_sq₀ (div_nonneg hARk.le hAR.le) hrhs_nn).mp hsq_le
  -- Interpolate general 1 ≤ s ≤ R via k = ⌊log₂(R / s)⌋
  refine ⟨xi, C_r * (2 : ℝ) ^ xi * M₀, hxi, by positivity, ?_⟩
  intro s R hs hsR
  have hs_pos : 0 < s := by linarith
  have hRs_ge1 : 1 ≤ R / s := (one_le_div hs_pos).mpr hsR
  let k : ℕ := Nat.floor (Real.log (R / s) / Real.log 2)
  have hk_le : (k : ℝ) ≤ Real.log (R / s) / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hRs_ge1) hlog2.le)
  have hlt_k1 : Real.log (R / s) / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2k_le : (2 : ℝ) ^ k ≤ R / s := by
    have h1 : Real.log 2 * (k : ℝ) ≤ Real.log (R / s) := by
      have := mul_le_mul_of_nonneg_left hk_le hlog2.le
      rwa [mul_div_cancel₀ _ hlog2.ne'] at this
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast] at h2
  have hlt_2k1 : R / s < (2 : ℝ) ^ (k + 1) := by
    have h1 : Real.log (R / s) < Real.log 2 * ((k : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left hlt_k1 hlog2
      rwa [mul_div_cancel₀ _ hlog2.ne'] at this
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    have hcast : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rwa [hcast, Real.rpow_natCast] at h2
  let R' : ℝ := R / (2 : ℝ) ^ k
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hR'_ge_s : s ≤ R' := by
    dsimp [R']; rw [le_div_iff₀ h2k_pos]
    have := (le_div_iff₀ hs_pos).mp h2k_le
    linarith
  have hR'_lt_2s : R' < 2 * s := by
    dsimp [R']; rw [div_lt_iff₀ h2k_pos]
    have := (div_lt_iff₀ hs_pos).mp hlt_2k1
    rw [pow_succ] at this
    linarith
  have hR'_over_s_le : R' / s ≤ 2 := (div_le_iff₀ hs_pos).mpr hR'_lt_2s.le
  have hR's_pos : 0 < R' / s := div_pos (by linarith) hs_pos
  have h1 := hA_iter k R (by
    have := (le_div_iff₀ hs_pos).mp h2k_le
    nlinarith)
  have h2 := hrough_up s R' hs hR'_ge_s
  have h2' : A s / A R' ≤ C_r * (2 : ℝ) ^ xi * (R' / s) ^ ((3 : ℝ) / 2 - xi) := by
    have hpow : (R' / s) ^ ((3 : ℝ) / 2) = (R' / s) ^ xi * (R' / s) ^ ((3 : ℝ) / 2 - xi) := by
      rw [← Real.rpow_add hR's_pos]; congr 1; ring
    have hxi_le : (R' / s) ^ xi ≤ (2 : ℝ) ^ xi :=
      Real.rpow_le_rpow hR's_pos.le hR'_over_s_le hxi.le
    calc A s / A R' ≤ C_r * (R' / s) ^ ((3 : ℝ) / 2) := h2
      _ = C_r * (R' / s) ^ xi * (R' / s) ^ ((3 : ℝ) / 2 - xi) := by rw [hpow]; ring
      _ ≤ C_r * (2 : ℝ) ^ xi * (R' / s) ^ ((3 : ℝ) / 2 - xi) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hR's_pos _).le
          exact mul_le_mul_of_nonneg_left hxi_le hCr.le
  have hAR : 0 < A R := hA_pos R (by linarith)
  have hAR' : 0 < A R' := hA_pos R' (by linarith)
  have hprod := mul_le_mul h2' h1 (div_nonneg hAR'.le hAR.le) (by positivity)
  have hcancel : A s / A R' * (A R' / A R) = A s / A R := by field_simp
  have hrhs : C_r * (2 : ℝ) ^ xi * (R' / s) ^ ((3 : ℝ) / 2 - xi) *
      (M₀ * ((2 : ℝ) ^ k) ^ ((3 : ℝ) / 2 - xi)) =
      C_r * (2 : ℝ) ^ xi * M₀ * (R / s) ^ ((3 : ℝ) / 2 - xi) := by
    have hmul : (R' / s) ^ ((3 : ℝ) / 2 - xi) * ((2 : ℝ) ^ k) ^ ((3 : ℝ) / 2 - xi) =
        (R / s) ^ ((3 : ℝ) / 2 - xi) := by
      rw [← Real.mul_rpow hR's_pos.le h2k_pos.le]
      congr 1; dsimp [R']; field_simp
    calc C_r * (2 : ℝ) ^ xi * (R' / s) ^ ((3 : ℝ) / 2 - xi) *
          (M₀ * ((2 : ℝ) ^ k) ^ ((3 : ℝ) / 2 - xi))
        = C_r * (2 : ℝ) ^ xi * M₀ *
          ((R' / s) ^ ((3 : ℝ) / 2 - xi) * ((2 : ℝ) ^ k) ^ ((3 : ℝ) / 2 - xi)) := by ring
      _ = C_r * (2 : ℝ) ^ xi * M₀ * (R / s) ^ ((3 : ℝ) / 2 - xi) := by rw [hmul]
  rw [hcancel, hrhs] at hprod
  exact hprod

/-! ### Block 1: Lattice cell geometry, Zhao uniform bounds, and Riemann sums -/

private lemma evenSide_dyadicHalf_nat (k : ℕ) : evenSide (dyadicHalf k) = 2 ^ (k + 1) := by
  unfold evenSide dyadicHalf
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  rw [Nat.sub_add_cancel h1, pow_succ']

lemma evenSide_dyadicHalf_real (k : ℕ) :
    (evenSide (dyadicHalf k) : ℝ) = (2 : ℝ) ^ (k + 1) := by
  exact_mod_cast evenSide_dyadicHalf_nat k

private lemma mesh_le_half {n : ℕ} (hn : 1 ≤ n) : mesh n ≤ 1 / 2 := by
  unfold mesh
  have h1 : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(1 : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  simpa using h1

private lemma mesh_le_one (n : ℕ) : mesh n ≤ 1 := by
  unfold mesh
  exact zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

private lemma mesh_tendsto_zero : Tendsto mesh atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine h1.congr fun n => ?_
  simp [mesh, zpow_neg]

private lemma round_eq_of_abs_sub_lt_half {t : ℝ} {m : ℤ} (h : |t - (m : ℝ)| < 1 / 2) :
    round t = m := by
  have hr : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
  have hdiff : |(m : ℝ) - (round t : ℝ)| < 1 := by
    have htri := abs_sub_le (m : ℝ) t (round t : ℝ)
    rw [abs_sub_comm (m : ℝ) t] at htri
    linarith
  have hdiff_int : |m - round t| < 1 := by exact_mod_cast hdiff
  have habs := abs_lt.mp hdiff_int
  omega

private lemma measurable_round : Measurable (round : ℝ → ℤ) := by
  refine Monotone.measurable ?_
  intro a b hab
  by_cases heq : a = b
  · rw [heq]
  · by_contra hlt
    push Not at hlt
    have h1 : |a - (round a : ℝ)| ≤ 1 / 2 := abs_sub_round a
    have h2 : |b - (round b : ℝ)| ≤ 1 / 2 := abs_sub_round b
    have h3 : (round b : ℝ) + 1 ≤ (round a : ℝ) := by exact_mod_cast hlt
    have hlt_ab : a < b := lt_of_le_of_ne hab heq
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]

private lemma shortestCoord_cast_zmod (n halfL : ℕ) (u : ZMod (sideCount n halfL)) :
    ((shortestCoord (sideCount n halfL) u : ℤ) : ZMod (sideCount n halfL)) = u := by
  unfold shortestCoord
  split_ifs
  · exact_mod_cast ZMod.natCast_zmod_val u
  · push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self, sub_zero]

private lemma shortestCoord_bounds (n halfL : ℕ) (u : ZMod (sideCount n halfL)) :
    -(((halfL + 1) * 2 ^ n : ℕ) : ℤ) ≤ shortestCoord (sideCount n halfL) u ∧
    shortestCoord (sideCount n halfL) u < (((halfL + 1) * 2 ^ n : ℕ) : ℤ) := by
  have hN : sideCount n halfL = 2 * ((halfL + 1) * 2 ^ n) := by
    unfold sideCount evenSide; ring
  have hlt := u.val_lt
  unfold shortestCoord
  split_ifs with h <;> omega

private lemma shortestCoord_intCast (n halfL : ℕ) (m : ℤ)
    (hlo : -(((halfL + 1) * 2 ^ n : ℕ) : ℤ) ≤ m)
    (hhi : m < (((halfL + 1) * 2 ^ n : ℕ) : ℤ)) :
    shortestCoord (sideCount n halfL) (m : ZMod (sideCount n halfL)) = m := by
  set M : ℕ := (halfL + 1) * 2 ^ n
  have hN : sideCount n halfL = 2 * M := by unfold sideCount evenSide M; ring
  have hval : ((m : ZMod (sideCount n halfL)).val : ℤ) = m % (sideCount n halfL : ℤ) :=
    ZMod.val_intCast m
  unfold shortestCoord
  by_cases hm : 0 ≤ m
  · have hmod : m % (sideCount n halfL : ℤ) = m :=
      Int.emod_eq_of_lt hm (by omega)
    have hcond : 2 * (m : ZMod (sideCount n halfL)).val < sideCount n halfL := by omega
    simp only [hcond, ↓reduceIte]
    omega
  · have hmod : m % (sideCount n halfL : ℤ) = m + (sideCount n halfL : ℤ) := by
      have h1 : (m + (sideCount n halfL : ℤ)) % (sideCount n halfL : ℤ) =
          m + (sideCount n halfL : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [← h1, Int.add_emod_right]
    have hcond : ¬ (2 * (m : ZMod (sideCount n halfL)).val < sideCount n halfL) := by omega
    simp only [hcond, ↓reduceIte]
    omega

private lemma sitePos_apply (n halfL : ℕ) (u : LatSite n halfL) (i : Fin 3) :
    sitePos n halfL u i = mesh n * (shortestCoord (sideCount n halfL) (u i) : ℝ) :=
  rfl

private lemma sitePos_sub_of_supNorm_lt (n halfL : ℕ) (u v : LatSite n halfL)
    (hu : supNorm (sitePos n halfL u) < (evenSide halfL : ℝ) / 4)
    (hv : supNorm (sitePos n halfL v) < (evenSide halfL : ℝ) / 4) :
    sitePos n halfL (u - v) = sitePos n halfL u - sitePos n halfL v := by
  ext i
  rw [PiLp.sub_apply, sitePos_apply, sitePos_apply, sitePos_apply, ← mul_sub]
  congr 1
  have ha : 0 < mesh n := LatticeBasics.mesh_pos n
  have hM_eq : (evenSide halfL : ℝ) / 2 = mesh n * (((halfL + 1) * 2 ^ n : ℕ) : ℝ) := by
    unfold evenSide mesh
    push_cast
    rw [zpow_neg, zpow_natCast]
    field_simp
  have hcoord : ∀ w : LatSite n halfL, supNorm (sitePos n halfL w) < (evenSide halfL : ℝ) / 4 →
      |(shortestCoord (sideCount n halfL) (w i) : ℝ)| < (((halfL + 1) * 2 ^ n : ℕ) : ℝ) / 2 := by
    intro w hw
    have hi : |sitePos n halfL w i| ≤ supNorm (sitePos n halfL w) := by
      unfold supNorm
      fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    rw [sitePos_apply, abs_mul, abs_of_pos ha] at hi
    have hlt : mesh n * |(shortestCoord (sideCount n halfL) (w i) : ℝ)| <
        mesh n * ((((halfL + 1) * 2 ^ n : ℕ) : ℝ) / 2) := by
      linarith
    exact lt_of_mul_lt_mul_left hlt ha.le
  have h1 := hcoord u hu
  have h2 := hcoord v hv
  set mu := shortestCoord (sideCount n halfL) (u i)
  set mv := shortestCoord (sideCount n halfL) (v i)
  have hdiff_abs : |(mu - mv : ℤ)| < (((halfL + 1) * 2 ^ n : ℕ) : ℤ) := by
    have hreal : |((mu - mv : ℤ) : ℝ)| < (((halfL + 1) * 2 ^ n : ℕ) : ℝ) := by
      calc |((mu - mv : ℤ) : ℝ)| = |(mu : ℝ) - (mv : ℝ)| := by push_cast; rfl
        _ ≤ |(mu : ℝ)| + |(mv : ℝ)| := abs_sub _ _
        _ < _ := by linarith
    exact_mod_cast hreal
  have hcast : ((mu - mv : ℤ) : ZMod (sideCount n halfL)) = (u - v) i := by
    simp only [Pi.sub_apply, Int.cast_sub, mu, mv, shortestCoord_cast_zmod]
  have hsc := shortestCoord_intCast n halfL (mu - mv)
    (by have := (abs_lt.mp hdiff_abs).1; omega)
    (by have := (abs_lt.mp hdiff_abs).2; omega)
  rw [hcast] at hsc
  rw [hsc]
  push_cast; rfl

/-- Open lattice cell centered at `sitePos n halfL u`. -/
private def openCell (n halfL : ℕ) (u : LatSite n halfL) : Set E3 :=
  {x : E3 | ∀ i : Fin 3,
    ((shortestCoord (sideCount n halfL) (u i) : ℝ) - 1 / 2) * mesh n < x i ∧
    x i < ((shortestCoord (sideCount n halfL) (u i) : ℝ) + 1 / 2) * mesh n}

private lemma openCell_measurableSet (n halfL : ℕ) (u : LatSite n halfL) :
    MeasurableSet (openCell n halfL u) := by
  have heq : openCell n halfL u = ⋂ i : Fin 3,
      {x : E3 | ((shortestCoord (sideCount n halfL) (u i) : ℝ) - 1 / 2) * mesh n < x i} ∩
      {x : E3 | x i < ((shortestCoord (sideCount n halfL) (u i) : ℝ) + 1 / 2) * mesh n} := by
    ext x; simp [openCell]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ i).measurable).inter
      (measurableSet_lt (PiLp.continuous_apply 2 _ i).measurable measurable_const)

private lemma openCell_mem_abs_sub {n halfL : ℕ} {u : LatSite n halfL} {x : E3}
    (hx : x ∈ openCell n halfL u) (i : Fin 3) :
    |x i - sitePos n halfL u i| < mesh n / 2 := by
  obtain ⟨hl, hr⟩ := hx i
  rw [sitePos_apply, abs_lt]
  constructor <;> linarith

private lemma openCell_mem_cellFillTorus {n halfL : ℕ} {u : LatSite n halfL} {x : E3}
    (hx : x ∈ openCell n halfL u) (F : LatSite n halfL → ℝ) :
    cellFillTorus n halfL F x = F u := by
  unfold cellFillTorus
  congr 1; ext i
  have ha : 0 < mesh n := LatticeBasics.mesh_pos n
  have hsub : |x i / mesh n - (shortestCoord (sideCount n halfL) (u i) : ℝ)| < 1 / 2 := by
    have h1 := openCell_mem_abs_sub hx i
    rw [sitePos_apply] at h1
    have h2 : |x i / mesh n - (shortestCoord (sideCount n halfL) (u i) : ℝ)| =
        |x i - mesh n * (shortestCoord (sideCount n halfL) (u i) : ℝ)| / mesh n := by
      rw [← abs_of_pos ha, ← abs_div, abs_of_pos ha]
      congr 1; field_simp
    rw [h2, div_lt_iff₀ ha]
    linarith
  rw [round_eq_of_abs_sub_lt_half hsub, shortestCoord_cast_zmod]

private lemma openCell_pairwise_disjoint (n halfL : ℕ) :
    Pairwise (Function.onFun Disjoint (openCell n halfL)) := by
  intro u v huv
  change Disjoint (openCell n halfL u) (openCell n halfL v)
  rw [Set.disjoint_left]
  intro x hxu hxv
  apply huv; ext i
  have h1 := openCell_mem_abs_sub hxu i
  have h2 := openCell_mem_abs_sub hxv i
  have ha : 0 < mesh n := LatticeBasics.mesh_pos n
  rw [sitePos_apply] at h1 h2
  have htri : |mesh n * (shortestCoord (sideCount n halfL) (u i) : ℝ) -
      mesh n * (shortestCoord (sideCount n halfL) (v i) : ℝ)| < mesh n := by
    have := abs_sub_le (mesh n * (shortestCoord (sideCount n halfL) (u i) : ℝ)) (x i)
      (mesh n * (shortestCoord (sideCount n halfL) (v i) : ℝ))
    rw [abs_sub_comm _ (x i)] at this
    linarith
  rw [← mul_sub, abs_mul, abs_of_pos ha] at htri
  have hlt1 : |(shortestCoord (sideCount n halfL) (u i) : ℝ) -
      (shortestCoord (sideCount n halfL) (v i) : ℝ)| < 1 := by
    nlinarith
  have hlt1_int : |shortestCoord (sideCount n halfL) (u i) -
      shortestCoord (sideCount n halfL) (v i)| < 1 := by exact_mod_cast hlt1
  have habs := abs_lt.mp hlt1_int
  have heq : shortestCoord (sideCount n halfL) (u i) =
      shortestCoord (sideCount n halfL) (v i) := by omega
  rw [← shortestCoord_cast_zmod n halfL (u i), ← shortestCoord_cast_zmod n halfL (v i), heq]

private lemma openCell_volume (n halfL : ℕ) (u : LatSite n halfL) :
    volume (openCell n halfL u) = ENNReal.ofReal ((mesh n) ^ 3) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  let box : Set (Fin 3 → ℝ) := Set.univ.pi fun i =>
    Ioo (((shortestCoord (sideCount n halfL) (u i) : ℝ) - 1 / 2) * mesh n)
      (((shortestCoord (sideCount n halfL) (u i) : ℝ) + 1 / 2) * mesh n)
  have hpre : openCell n halfL u = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' box := by
    ext x; simp [openCell, box]
  rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet]
  change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) box = _
  rw [Measure.pi_pi]
  have ha : 0 < mesh n := LatticeBasics.mesh_pos n
  have hlen : ∀ i : Fin 3,
      volume (Ioo (((shortestCoord (sideCount n halfL) (u i) : ℝ) - 1 / 2) * mesh n)
        (((shortestCoord (sideCount n halfL) (u i) : ℝ) + 1 / 2) * mesh n)) =
      ENNReal.ofReal (mesh n) := fun i => by
    rw [Real.volume_Ioo]; congr 1; ring
  simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow ha.le]

private lemma cube_sdiff_iUnion_openCell_null {n halfL : ℕ} {R : ℝ}
    (hR : R + mesh n ≤ (evenSide halfL : ℝ) / 2) :
    volume (cube R \ ⋃ u : LatSite n halfL, openCell n halfL u) = 0 := by
  have ha : 0 < mesh n := LatticeBasics.mesh_pos n
  -- Any point in cube R outside all openCell lies on a half-integer hyperplane x i = (m + 1/2) * a
  let badPlane (i : Fin 3) (m : ℤ) : Set E3 :=
    {x : E3 | x i = ((m : ℝ) + 1 / 2) * mesh n}
  have hplane_null : ∀ (i : Fin 3) (m : ℤ), volume (badPlane i m) = 0 := by
    intro i m
    have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) volume volume :=
      PiLp.volume_preserving_ofLp (Fin 3)
    let S : Set (Fin 3 → ℝ) := Set.univ.pi fun j =>
      if j = i then {((m : ℝ) + 1 / 2) * mesh n} else univ
    have hpre : badPlane i m = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' S := by
      ext x
      simp only [badPlane, S, mem_ofPred_eq, mem_preimage, mem_univ_pi]
      constructor
      · intro h j; split_ifs with hj
        · subst hj; exact h
        · trivial
      · intro h; simpa using h i
    have hSmeas : MeasurableSet S := MeasurableSet.univ_pi fun j => by
      split_ifs
      · exact measurableSet_singleton _
      · exact MeasurableSet.univ
    rw [hpre, hmp.measure_preimage hSmeas.nullMeasurableSet]
    change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) S = 0
    rw [Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp
  have hsub : cube R \ ⋃ u : LatSite n halfL, openCell n halfL u ⊆
      ⋃ (i : Fin 3) (m : ℤ), badPlane i m := by
    intro x ⟨hxR, hxnot⟩
    by_contra hnotplane
    simp only [mem_iUnion, badPlane, mem_ofPred_eq, not_exists] at hnotplane
    apply hxnot
    let m : Fin 3 → ℤ := fun i => round (x i / mesh n)
    have hM_eq : (evenSide halfL : ℝ) / 2 = mesh n * (((halfL + 1) * 2 ^ n : ℕ) : ℝ) := by
      unfold evenSide mesh; push_cast; rw [zpow_neg, zpow_natCast]; field_simp
    have hm_bounds : ∀ i : Fin 3,
        -(((halfL + 1) * 2 ^ n : ℕ) : ℤ) ≤ m i ∧ m i < (((halfL + 1) * 2 ^ n : ℕ) : ℤ) := by
      intro i
      have hxi : |x i| ≤ R := by
        have h1 : |x i| ≤ supNorm x := by
          unfold supNorm; fin_cases i
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        exact h1.trans hxR
      have hsub1 : |x i / mesh n - (m i : ℝ)| ≤ 1 / 2 := abs_sub_round _
      have hmi_abs : |(m i : ℝ)| ≤ |x i| / mesh n + 1 / 2 := by
        have htri := abs_sub_le (m i : ℝ) (x i / mesh n) 0
        simp only [sub_zero] at htri
        rw [abs_sub_comm (m i : ℝ), abs_div, abs_of_pos ha] at htri
        linarith
      have hlt_M : |(m i : ℝ)| < (((halfL + 1) * 2 ^ n : ℕ) : ℝ) := by
        have h1 : |x i| / mesh n + 1 / 2 ≤ R / mesh n + 1 / 2 := by gcongr
        have h2 : R / mesh n + 1 / 2 < (evenSide halfL : ℝ) / 2 / mesh n := by
          have : (R + mesh n / 2) / mesh n = R / mesh n + 1 / 2 := by field_simp
          rw [← this]
          exact div_lt_div_of_pos_right (by linarith) ha
        have h3 : (evenSide halfL : ℝ) / 2 / mesh n = (((halfL + 1) * 2 ^ n : ℕ) : ℝ) := by
          rw [hM_eq, mul_div_cancel_left₀ _ ha.ne']
        linarith
      have hlt_int : |m i| < (((halfL + 1) * 2 ^ n : ℕ) : ℤ) := by exact_mod_cast hlt_M
      have habs := abs_lt.mp hlt_int
      omega
    let u : LatSite n halfL := fun i => (m i : ZMod (sideCount n halfL))
    refine mem_iUnion.mpr ⟨u, fun i => ?_⟩
    have hsc : shortestCoord (sideCount n halfL) (u i) = m i :=
      shortestCoord_intCast n halfL (m i) (hm_bounds i).1 (hm_bounds i).2
    rw [hsc]
    have habs : |x i / mesh n - (m i : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hne1 : x i ≠ ((m i : ℝ) + 1 / 2) * mesh n := hnotplane i (m i)
    have hne2 : x i ≠ (((m i - 1 : ℤ) : ℝ) + 1 / 2) * mesh n := hnotplane i (m i - 1)
    have hmul : |x i - (m i : ℝ) * mesh n| ≤ mesh n / 2 := by
      have : |x i / mesh n - (m i : ℝ)| = |x i - (m i : ℝ) * mesh n| / mesh n := by
        rw [← abs_of_pos ha, ← abs_div, abs_of_pos ha]; congr 1; field_simp
      rw [this, div_le_iff₀ ha] at habs
      linarith
    obtain ⟨hl, hr⟩ := abs_le.mp hmul
    push_cast at hne2
    constructor
    · exact lt_of_le_of_ne (by linarith) (fun h => hne2 (by linarith))
    · exact lt_of_le_of_ne (by linarith) (fun h => hne1 (by linarith))
  exact measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun m => hplane_null i m)

private lemma cellFillInt_measurable (a : ℝ) (F : (Fin 3 → ℤ) → ℝ) :
    Measurable (cellFillInt a F) := by
  have hinner : Measurable (fun x : E3 => (fun i : Fin 3 => round (x i / a))) :=
    measurable_pi_iff.mpr fun i =>
      measurable_round.comp (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable).div_const a)
  exact measurable_of_countable F |>.comp hinner

private lemma cellFillTorus_measurable (n halfL : ℕ) (S : LatSite n halfL → ℝ) :
    Measurable (cellFillTorus n halfL S) := by
  have hinner : Measurable (fun x : E3 =>
      (fun i : Fin 3 => (round (x i / mesh n) : ZMod (sideCount n halfL)))) :=
    measurable_pi_iff.mpr fun i =>
      (measurable_of_countable _).comp
        (measurable_round.comp
          (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable).div_const (mesh n)))
  exact (measurable_of_countable S).comp hinner

private lemma G_a_cell_bdd_on_cube (S : Phi4Data) (n : ℕ) (R : ℝ) :
    ∃ M : ℝ, ∀ x ∈ cube R, |S.G_a_cell n x| ≤ M := by
  have ha : 0 < mesh n := LatticeBasics.mesh_pos n
  let K : ℤ := Nat.ceil (|R| / mesh n) + 2
  let I : Finset ℤ := Finset.Icc (-K) K
  let box : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ : Fin 3 => I
  refine ⟨∑ z ∈ box, |S.G_a n z|, fun x hx => ?_⟩
  have hmem : (fun i : Fin 3 => round (x i / mesh n)) ∈ box := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hxi : |x i| ≤ R := by
      have h1 : |x i| ≤ supNorm x := by
        unfold supNorm; fin_cases i
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      exact h1.trans hx
    have h1 : |x i / mesh n - (round (x i / mesh n) : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have h2 : |(round (x i / mesh n) : ℝ)| ≤ |R| / mesh n + 1 / 2 := by
      have htri := abs_sub_le (round (x i / mesh n) : ℝ) (x i / mesh n) 0
      simp only [sub_zero] at htri
      rw [abs_sub_comm (round (x i / mesh n) : ℝ), abs_div, abs_of_pos ha] at htri
      have h3 : |x i| / mesh n ≤ |R| / mesh n :=
        div_le_div_of_nonneg_right (hxi.trans (le_abs_self R)) ha.le
      linarith
    have h3 : |(round (x i / mesh n) : ℝ)| ≤ (K : ℝ) := by
      have hceil : |R| / mesh n ≤ (Nat.ceil (|R| / mesh n) : ℝ) := Nat.le_ceil _
      push_cast [K]; linarith
    have h4 : |round (x i / mesh n)| ≤ K := by exact_mod_cast h3
    exact abs_le.mp h4
  exact Finset.single_le_sum (f := fun z => |S.G_a n z|) (fun _ _ => abs_nonneg _) hmem

private lemma isFiniteMeasure_cube (R : ℝ) : IsFiniteMeasure (volume.restrict (cube R)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    rcases le_total 0 R with hR | hR
    · rw [Analysis3D.cube_volume hR]; exact ENNReal.ofReal_lt_top
    · exact lt_of_le_of_lt (measure_mono (fun x hx => hx.trans (by linarith : R ≤ 1)))
        (by rw [Analysis3D.cube_volume zero_le_one]; exact ENNReal.ofReal_lt_top)⟩

private lemma G_a_cell_memLp_cube (S : Phi4Data) (n : ℕ) (R : ℝ) :
    MemLp (S.G_a_cell n) 2 (volume.restrict (cube R)) := by
  obtain ⟨M, hM⟩ := G_a_cell_bdd_on_cube S n R
  haveI := isFiniteMeasure_cube R
  refine MemLp.of_bound (cellFillInt_measurable (mesh n) (S.G_a n)).aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem (Analysis3D.cube_measurableSet R)] with x hx
  simpa [Real.norm_eq_abs] using hM x hx

private lemma S_cell_memLp_cube (S : Phi4Data) (n halfL : ℕ) (R : ℝ) :
    MemLp (S.S_cell n halfL) 2 (volume.restrict (cube R)) := by
  haveI := isFiniteMeasure_cube R
  refine MemLp.of_bound (cellFillTorus_measurable n halfL (S.S_lat n halfL)).aestronglyMeasurable
    (∑ u : LatSite n halfL, |S.S_lat n halfL u|) (Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs, Phi4Data.S_cell, cellFillTorus] using
    Finset.single_le_sum (f := fun u => |S.S_lat n halfL u|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)

/-- Uniform bounds on `A_a n R` for `n ≥ 1` and `R ≥ 1` from `ZhaoInputs`. -/
private lemma A_a_uniform_bounds {S : Phi4Data} (hZ : ZhaoInputs S)
    {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 1 ≤ R) :
    0 < S.A_a n R ∧
    (hZ.c_Z / hZ.C_Z) * R ^ (-(3 : ℝ) / 2) ≤ S.A_a n R ∧
    S.A_a n R ≤ (hZ.C_Z / hZ.c_Z) * R⁻¹ := by
  have ha1 : mesh n ≤ 1 := mesh_le_one n
  have hcomp1 := (hZ.comp n hn).2 1 ha1 le_rfl
  simp only [inv_one, mul_one] at hcomp1
  have hrough := hZ.rough n hn 1 R ha1 hR
  have hAR_pos : 0 < S.A_a n R := hrough.1
  have hRpos : 0 < R := by linarith
  have hcZ := hZ.hc_Z
  have hCZ := hZ.hC_Z
  refine ⟨hAR_pos, ?_, ?_⟩
  · have hup := hrough.2.2
    rw [div_one, div_le_iff₀ hAR_pos] at hup
    have h1 : hZ.c_Z ≤ hZ.C_Z * R ^ ((3 : ℝ) / 2) * S.A_a n R := hcomp1.1.trans hup
    have hpow : R ^ (-(3 : ℝ) / 2) = (R ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hRpos.le]
    rw [hpow, div_mul_eq_mul_div, div_le_iff₀ hCZ, mul_comm (S.A_a n R),
      ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hRpos _)]
    linarith
  · have hlo := hrough.2.1
    rw [div_one, le_div_iff₀ hAR_pos] at hlo
    have h1 : hZ.c_Z * R * S.A_a n R ≤ hZ.C_Z := hlo.trans hcomp1.2
    rw [div_mul_eq_mul_div, le_div_iff₀ hcZ, ← div_eq_mul_inv, le_div_iff₀ hRpos]
    linarith

private lemma G_a_cell_nonneg {S : Phi4Data} (hZ : ZhaoInputs S) {n : ℕ} (hn : 1 ≤ n) (x : E3) :
    0 ≤ S.G_a_cell n x := by
  have h1 := ((hZ.comp n hn).1 x).1
  have h2 := (hZ.rough n hn (max (supNorm x) (mesh n)) (max (supNorm x) (mesh n))
    (le_max_right _ _) le_rfl).1
  have := hZ.hc_Z
  nlinarith

private lemma G_a_cell_L2_cube_bound {S : Phi4Data} (hZ : ZhaoInputs S)
    {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 1 ≤ R) :
    ∫ x in cube R, (S.G_a_cell n x) ^ 2 ≤ hZ.C_Z * (hZ.C_Z / hZ.c_Z) ^ 2 * R := by
  have hbub := hZ.bubble n hn R hR
  have hlam : 0 ≤ (12 * S.lam)⁻¹ := inv_nonneg.mpr (by linarith [S.hlam])
  have hA := A_a_uniform_bounds hZ hn hR
  have hRpos : 0 < R := by linarith
  have hCZ := hZ.hC_Z
  have hAsq : (S.A_a n R) ^ 2 ≤ ((hZ.C_Z / hZ.c_Z) * R⁻¹) ^ 2 :=
    pow_le_pow_left₀ hA.1.le hA.2.2 2
  have h1 : ∫ x in cube R, (S.G_a_cell n x) ^ 2 ≤ hZ.C_Z * R ^ 3 * (S.A_a n R) ^ 2 := by linarith
  calc ∫ x in cube R, (S.G_a_cell n x) ^ 2
      ≤ hZ.C_Z * R ^ 3 * (S.A_a n R) ^ 2 := h1
    _ ≤ hZ.C_Z * R ^ 3 * ((hZ.C_Z / hZ.c_Z) * R⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left hAsq (by positivity)
    _ = hZ.C_Z * (hZ.C_Z / hZ.c_Z) ^ 2 * R := by field_simp

/-- Uniform bound on `∫ x in cube R, S.S_cell n halfL x` when `R ≤ L / 10`. -/
private lemma S_cell_cube_integral_bound {S : Phi4Data} (hZ : ZhaoInputs S)
    {n halfL : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 1 ≤ R)
    (hRL : R ≤ (evenSide halfL : ℝ) / 10)
    (hdiff : ∀ x : E3, supNorm x ≤ (evenSide halfL : ℝ) / 10 →
      |S.S_cell n halfL x - S.G_a_cell n x| ≤ hZ.C_Z * S.A_a n (evenSide halfL : ℝ)) :
    ∫ x in cube R, S.S_cell n halfL x ≤
      (hZ.C_Z / hZ.c_Z) * R ^ 2 + (2 * R) ^ 3 * (hZ.C_Z ^ 2 / hZ.c_Z) := by
  have hRpos : 0 < R := by linarith
  have hcZ := hZ.hc_Z
  have hCZ := hZ.hC_Z
  have hL1 : (1 : ℝ) ≤ (evenSide halfL : ℝ) := by
    have : 1 ≤ evenSide halfL := by unfold evenSide; omega
    exact_mod_cast this
  have hAR := A_a_uniform_bounds hZ hn hR
  have hAL := A_a_uniform_bounds hZ hn hL1
  haveI := isFiniteMeasure_cube R
  have hS_int : IntegrableOn (S.S_cell n halfL) (cube R) volume :=
    (S_cell_memLp_cube S n halfL R).integrable one_le_two
  have hG_int : IntegrableOn (S.G_a_cell n) (cube R) volume :=
    (G_a_cell_memLp_cube S n R).integrable one_le_two
  have hpt : ∀ x ∈ cube R, S.S_cell n halfL x ≤
      S.G_a_cell n x + hZ.C_Z * S.A_a n (evenSide halfL : ℝ) := by
    intro x hx
    have := (abs_le.mp (hdiff x (hx.trans hRL))).2
    linarith
  have hle : ∫ x in cube R, S.S_cell n halfL x ≤
      ∫ x in cube R, (S.G_a_cell n x + hZ.C_Z * S.A_a n (evenSide halfL : ℝ)) :=
    setIntegral_mono_on hS_int (hG_int.add (integrableOn_const (by
      rw [Analysis3D.cube_volume hRpos.le]; exact ENNReal.ofReal_lt_top.ne)))
      (Analysis3D.cube_measurableSet R) hpt
  rw [integral_add hG_int (integrable_const _), setIntegral_const,
    Measure.real_def, Analysis3D.cube_volume hRpos.le,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hle
  have hG_eq : ∫ x in cube R, S.G_a_cell n x = R ^ 3 * S.A_a n R := by
    unfold Phi4Data.A_a cubeAverage
    rw [← mul_assoc, ← Real.rpow_natCast R 3, ← Real.rpow_add hRpos]
    norm_num
  have hterm1 : R ^ 3 * S.A_a n R ≤ (hZ.C_Z / hZ.c_Z) * R ^ 2 := by
    calc R ^ 3 * S.A_a n R ≤ R ^ 3 * ((hZ.C_Z / hZ.c_Z) * R⁻¹) :=
          mul_le_mul_of_nonneg_left hAR.2.2 (by positivity)
      _ = (hZ.C_Z / hZ.c_Z) * R ^ 2 := by field_simp
  have hterm2 : hZ.C_Z * S.A_a n (evenSide halfL : ℝ) ≤ hZ.C_Z ^ 2 / hZ.c_Z := by
    have hLinv : ((evenSide halfL : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
    calc hZ.C_Z * S.A_a n (evenSide halfL : ℝ)
        ≤ hZ.C_Z * ((hZ.C_Z / hZ.c_Z) * ((evenSide halfL : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left hAL.2.2 hZ.hC_Z.le
      _ ≤ hZ.C_Z * ((hZ.C_Z / hZ.c_Z) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLinv (by positivity)) hZ.hC_Z.le
      _ = hZ.C_Z ^ 2 / hZ.c_Z := by ring
  have hterm2' : (2 * R) ^ 3 * (hZ.C_Z * S.A_a n (evenSide halfL : ℝ)) ≤
      (2 * R) ^ 3 * (hZ.C_Z ^ 2 / hZ.c_Z) :=
    mul_le_mul_of_nonneg_left hterm2 (by positivity)
  linarith

/-- Uniform lattice covariance and `L^{2p}` bound for ANY bounded lattice weight supported
inside `cube R`, independent of `n` and `halfL`. -/
private lemma lattice_smear_L2_bound_weight {S : Phi4Data} (hZ : ZhaoInputs S)
    {n halfL : ℕ} (hn : 1 ≤ n) {R M : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hRL : 2 * R + 1 ≤ (evenSide halfL : ℝ) / 10)
    (hSnn : ∀ u : LatSite n halfL, 0 ≤ S.S_lat n halfL u)
    (hdiff : ∀ x : E3, supNorm x ≤ (evenSide halfL : ℝ) / 10 →
      |S.S_cell n halfL x - S.G_a_cell n x| ≤ hZ.C_Z * S.A_a n (evenSide halfL : ℝ))
    (h : LatSite n halfL → ℝ)
    (hh_nn : ∀ u, 0 ≤ h u)
    (hh_bdd : ∀ u, h u ≤ M)
    (hh_supp : ∀ u, h u ≠ 0 → supNorm (sitePos n halfL u) ≤ R) :
    ∫ φ, ((mesh n) ^ 3 * ∑ u : LatSite n halfL, h u * φ u) ^ 2
      ∂(latticeGibbsMeasure n halfL S.lam (S.b_c n)) ≤
    M ^ 2 * (2 * (R + 1)) ^ 3 *
      ((hZ.C_Z / hZ.c_Z) * (2 * R + 1) ^ 2 + (2 * (2 * R + 1)) ^ 3 * (hZ.C_Z ^ 2 / hZ.c_Z)) := by
  have ha : 0 < mesh n := LatticeBasics.mesh_pos n
  have ha1 : mesh n ≤ 1 := mesh_le_one n
  have hsq : (fun φ : LatSite n halfL → ℝ => ((mesh n) ^ 3 * ∑ u, h u * φ u) ^ 2) =
      fun φ => ((mesh n) ^ 3 * ∑ u, h u * φ u) * ((mesh n) ^ 3 * ∑ u, h u * φ u) := by
    funext φ; ring
  rw [hsq, LatticeBasics.latticeSmear_cov_eq n halfL S.lam (S.b_c n) S.hlam h h]
  let U : Finset (LatSite n halfL) :=
    Finset.univ.filter fun u => supNorm (sitePos n halfL u) ≤ R
  let W : Finset (LatSite n halfL) :=
    Finset.univ.filter fun w => supNorm (sitePos n halfL w) ≤ 2 * R
  have hsub_u : ∀ u ∈ U, openCell n halfL u ⊆ cube (R + 1) := by
    intro u hu x hx
    have huR : supNorm (sitePos n halfL u) ≤ R := (Finset.mem_filter.mp hu).2
    have hcoord : ∀ i : Fin 3, |x i| ≤ R + 1 := fun i => by
      have h1 := openCell_mem_abs_sub hx i
      have h2 : |sitePos n halfL u i| ≤ R := by
        have : |sitePos n halfL u i| ≤ supNorm (sitePos n halfL u) := by
          unfold supNorm; fin_cases i
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        exact this.trans huR
      have htri := abs_sub_le (x i) (sitePos n halfL u i) 0
      simp only [sub_zero] at htri
      linarith
    exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))
  have hsub_w : ∀ w ∈ W, openCell n halfL w ⊆ cube (2 * R + 1) := by
    intro w hw x hx
    have hwR : supNorm (sitePos n halfL w) ≤ 2 * R := (Finset.mem_filter.mp hw).2
    have hcoord : ∀ i : Fin 3, |x i| ≤ 2 * R + 1 := fun i => by
      have h1 := openCell_mem_abs_sub hx i
      have h2 : |sitePos n halfL w i| ≤ 2 * R := by
        have : |sitePos n halfL w i| ≤ supNorm (sitePos n halfL w) := by
          unfold supNorm; fin_cases i
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        exact this.trans hwR
      have htri := abs_sub_le (x i) (sitePos n halfL w i) 0
      simp only [sub_zero] at htri
      linarith
    exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))
  have hcard_U : (mesh n) ^ 3 * (U.card : ℝ) ≤ (2 * (R + 1)) ^ 3 := by
    have hdisj : Set.PairwiseDisjoint (U : Set (LatSite n halfL)) (openCell n halfL) :=
      fun u _ v _ huv => openCell_pairwise_disjoint n halfL huv
    have hvol_le : volume (⋃ u ∈ U, openCell n halfL u) ≤ volume (cube (R + 1)) :=
      measure_mono (Set.iUnion₂_subset hsub_u)
    rw [measure_biUnion_finset hdisj (fun u _ => openCell_measurableSet n halfL u)] at hvol_le
    simp_rw [openCell_volume] at hvol_le
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Analysis3D.cube_volume (by linarith)] at hvol_le
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
    linarith
  have hsum_W : (mesh n) ^ 3 * ∑ w ∈ W, S.S_lat n halfL w ≤
      ∫ x in cube (2 * R + 1), S.S_cell n halfL x := by
    have hdisj : Set.PairwiseDisjoint (W : Set (LatSite n halfL)) (openCell n halfL) :=
      fun u _ v _ huv => openCell_pairwise_disjoint n halfL huv
    haveI := isFiniteMeasure_cube (2 * R + 1)
    have hS_int : IntegrableOn (S.S_cell n halfL) (cube (2 * R + 1)) volume :=
      (S_cell_memLp_cube S n halfL (2 * R + 1)).integrable one_le_two
    have hcell_eq : ∀ w ∈ W,
        ∫ x in openCell n halfL w, S.S_cell n halfL x = (mesh n) ^ 3 * S.S_lat n halfL w := by
      intro w _
      unfold Phi4Data.S_cell
      rw [setIntegral_congr_fun (openCell_measurableSet n halfL w) (fun x hx =>
        openCell_mem_cellFillTorus hx (S.S_lat n halfL)),
        setIntegral_const, Measure.real_def, openCell_volume,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_congr rfl hcell_eq,
      ← integral_biUnion_finset W (fun w _ => openCell_measurableSet n halfL w) hdisj
        (fun w hw => hS_int.mono_set (hsub_w w hw))]
    exact setIntegral_mono_set hS_int
      (Eventually.of_forall fun x => hSnn _)
      (Eventually.of_forall (Set.iUnion₂_subset hsub_w))
  have hinner : ∀ u ∈ U,
      (mesh n) ^ 3 * ∑ v : LatSite n halfL, h v * S.S_lat n halfL (u - v) ≤
      M * ∫ x in cube (2 * R + 1), S.S_cell n halfL x := by
    intro u hu
    have huR : supNorm (sitePos n halfL u) ≤ R := (Finset.mem_filter.mp hu).2
    have hle1 : ∑ v : LatSite n halfL, h v * S.S_lat n halfL (u - v) ≤
        ∑ v ∈ U, M * S.S_lat n halfL (u - v) := by
      rw [← Finset.sum_subset (Finset.subset_univ U) (fun v _ hv => by
        have h0 : h v = 0 := by
          by_contra hne
          exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hh_supp v hne⟩)
        simp [h0])]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hh_bdd v) (hSnn _)
    have hle2 : ∑ v ∈ U, S.S_lat n halfL (u - v) ≤ ∑ w ∈ W, S.S_lat n halfL w := by
      have himg : ∑ v ∈ U, S.S_lat n halfL (u - v) =
          ∑ w ∈ U.image (fun v => u - v), S.S_lat n halfL w := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact sub_right_injective hab
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => hSnn w)
      intro w hw
      obtain ⟨v, hvU, rfl⟩ := Finset.mem_image.mp hw
      have hvR : supNorm (sitePos n halfL v) ≤ R := (Finset.mem_filter.mp hvU).2
      have hRL4 : R < (evenSide halfL : ℝ) / 4 := by linarith
      have hpos_sub := sitePos_sub_of_supNorm_lt n halfL u v (huR.trans_lt hRL4) (hvR.trans_lt hRL4)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hpos_sub]
      have hcoord : ∀ i : Fin 3, |(sitePos n halfL u - sitePos n halfL v) i| ≤ 2 * R := fun i => by
        rw [PiLp.sub_apply]
        have h1 : |sitePos n halfL u i| ≤ R := by
          have : |sitePos n halfL u i| ≤ supNorm (sitePos n halfL u) := by
            unfold supNorm; fin_cases i
            · exact le_max_left _ _
            · exact le_trans (le_max_left _ _) (le_max_right _ _)
            · exact le_trans (le_max_right _ _) (le_max_right _ _)
          exact this.trans huR
        have h2 : |sitePos n halfL v i| ≤ R := by
          have : |sitePos n halfL v i| ≤ supNorm (sitePos n halfL v) := by
            unfold supNorm; fin_cases i
            · exact le_max_left _ _
            · exact le_trans (le_max_left _ _) (le_max_right _ _)
            · exact le_trans (le_max_right _ _) (le_max_right _ _)
          exact this.trans hvR
        calc |sitePos n halfL u i - sitePos n halfL v i|
            ≤ |sitePos n halfL u i| + |sitePos n halfL v i| := abs_sub _ _
          _ ≤ 2 * R := by linarith
      exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))
    rw [← Finset.mul_sum] at hle1
    calc (mesh n) ^ 3 * ∑ v : LatSite n halfL, h v * S.S_lat n halfL (u - v)
        ≤ (mesh n) ^ 3 * (M * ∑ v ∈ U, S.S_lat n halfL (u - v)) :=
          mul_le_mul_of_nonneg_left hle1 (pow_pos ha 3).le
      _ = M * ((mesh n) ^ 3 * ∑ v ∈ U, S.S_lat n halfL (u - v)) := by ring
      _ ≤ M * ((mesh n) ^ 3 * ∑ w ∈ W, S.S_lat n halfL w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle2 (pow_pos ha 3).le) hM
      _ ≤ M * ∫ x in cube (2 * R + 1), S.S_cell n halfL x :=
          mul_le_mul_of_nonneg_left hsum_W hM
  have hS_int_bdd := S_cell_cube_integral_bound hZ hn (by linarith : 1 ≤ 2 * R + 1) hRL hdiff
  have hS_int_nn : 0 ≤ ∫ x in cube (2 * R + 1), S.S_cell n halfL x :=
    setIntegral_nonneg (Analysis3D.cube_measurableSet _) fun _ _ => hSnn _
  have hdouble : (mesh n) ^ 6 * ∑ u : LatSite n halfL, ∑ v : LatSite n halfL,
      h u * h v * latticeTwoPoint n halfL S.lam (S.b_c n) (u - v) ≤
      (mesh n) ^ 3 * (U.card : ℝ) * (M ^ 2 * ∫ x in cube (2 * R + 1), S.S_cell n halfL x) := by
    have hrewrite :
        (mesh n) ^ 6 * ∑ u : LatSite n halfL, ∑ v : LatSite n halfL,
          h u * h v * latticeTwoPoint n halfL S.lam (S.b_c n) (u - v) =
        (mesh n) ^ 3 * ∑ u ∈ U,
          h u * ((mesh n) ^ 3 * ∑ v : LatSite n halfL, h v * S.S_lat n halfL (u - v)) := by
      have hsubU : ∑ u : LatSite n halfL,
          h u * ((mesh n) ^ 3 * ∑ v : LatSite n halfL, h v * S.S_lat n halfL (u - v)) =
          ∑ u ∈ U,
          h u * ((mesh n) ^ 3 * ∑ v : LatSite n halfL, h v * S.S_lat n halfL (u - v)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ U) fun u _ hu => ?_
        have h0 : h u = 0 := by
          by_contra hne
          exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hh_supp u hne⟩)
        simp [h0]
      rw [← hsubU, show (mesh n) ^ 6 = (mesh n) ^ 3 * (mesh n) ^ 3 by ring, mul_assoc,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold Phi4Data.S_lat; ring
    rw [hrewrite]
    have hsum_le : ∑ u ∈ U,
        h u * ((mesh n) ^ 3 * ∑ v : LatSite n halfL, h v * S.S_lat n halfL (u - v)) ≤
        ∑ _u ∈ U, (M ^ 2 * ∫ x in cube (2 * R + 1), S.S_cell n halfL x) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have h1 := hinner u hu
      have h2 := hh_bdd u
      have h3 : 0 ≤ (mesh n) ^ 3 * ∑ v : LatSite n halfL, h v * S.S_lat n halfL (u - v) :=
        mul_nonneg (pow_pos ha 3).le (Finset.sum_nonneg fun v _ => mul_nonneg (hh_nn v) (hSnn _))
      calc h u * ((mesh n) ^ 3 * ∑ v : LatSite n halfL, h v * S.S_lat n halfL (u - v))
          ≤ M * (M * ∫ x in cube (2 * R + 1), S.S_cell n halfL x) :=
            mul_le_mul h2 h1 h3 hM
        _ = M ^ 2 * ∫ x in cube (2 * R + 1), S.S_cell n halfL x := by ring
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    calc (mesh n) ^ 3 * ∑ u ∈ U,
          h u * ((mesh n) ^ 3 * ∑ v : LatSite n halfL, h v * S.S_lat n halfL (u - v))
        ≤ (mesh n) ^ 3 * ((U.card : ℝ) * (M ^ 2 * ∫ x in cube (2 * R + 1), S.S_cell n halfL x)) :=
          mul_le_mul_of_nonneg_left hsum_le (pow_pos ha 3).le
      _ = (mesh n) ^ 3 * (U.card : ℝ) * (M ^ 2 * ∫ x in cube (2 * R + 1), S.S_cell n halfL x) := by
          ring
  calc (mesh n) ^ 6 * ∑ u : LatSite n halfL, ∑ v : LatSite n halfL,
        h u * h v * latticeTwoPoint n halfL S.lam (S.b_c n) (u - v)
      ≤ (mesh n) ^ 3 * (U.card : ℝ) * (M ^ 2 * ∫ x in cube (2 * R + 1), S.S_cell n halfL x) :=
        hdouble
    _ ≤ (2 * (R + 1)) ^ 3 * (M ^ 2 * ∫ x in cube (2 * R + 1), S.S_cell n halfL x) :=
        mul_le_mul_of_nonneg_right hcard_U (by positivity)
    _ ≤ (2 * (R + 1)) ^ 3 * (M ^ 2 *
          ((hZ.C_Z / hZ.c_Z) * (2 * R + 1) ^ 2 + (2 * (2 * R + 1)) ^ 3 * (hZ.C_Z ^ 2 / hZ.c_Z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_int_bdd (sq_nonneg M)) (by positivity)
    _ = M ^ 2 * (2 * (R + 1)) ^ 3 *
          ((hZ.C_Z / hZ.c_Z) * (2 * R + 1) ^ 2 + (2 * (2 * R + 1)) ^ 3 * (hZ.C_Z ^ 2 / hZ.c_Z)) := by
        ring

/-- Uniform `L^{2p}` bound for ANY signed lattice weight `h` with `|h u| ≤ M` supported in `cube R`. -/
lemma lattice_smear_L2p_bound_signed {S : Phi4Data} (hZ : ZhaoInputs S) (hH : HuangInputs S)
    {n halfL : ℕ} (hn : 1 ≤ n) {R M : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hRL : 2 * R + 1 ≤ (evenSide halfL : ℝ) / 10)
    (hSnn : ∀ u : LatSite n halfL, 0 ≤ S.S_lat n halfL u)
    (hdiff : ∀ x : E3, supNorm x ≤ (evenSide halfL : ℝ) / 10 →
      |S.S_cell n halfL x - S.G_a_cell n x| ≤ hZ.C_Z * S.A_a n (evenSide halfL : ℝ))
    (p : ℕ) (h : LatSite n halfL → ℝ)
    (hh_bdd : ∀ u, |h u| ≤ M)
    (hh_supp : ∀ u, h u ≠ 0 → supNorm (sitePos n halfL u) ≤ R) :
    let K_R : ℝ := (2 * (R + 1)) ^ 3 *
      ((hZ.C_Z / hZ.c_Z) * (2 * R + 1) ^ 2 + (2 * (2 * R + 1)) ^ 3 * (hZ.C_Z ^ 2 / hZ.c_Z))
    ∫ φ, ((mesh n) ^ 3 * ∑ u : LatSite n halfL, h u * φ u) ^ (2 * p)
      ∂(latticeGibbsMeasure n halfL S.lam (S.b_c n)) ≤
    (2 : ℝ) ^ (2 * p + 1) * (Nat.doubleFactorial (2 * p - 1) : ℝ) * (M ^ 2 * K_R) ^ p := by
  dsimp only
  set μ := latticeGibbsMeasure n halfL S.lam (S.b_c n)
  let hp : LatSite n halfL → ℝ := fun u => max (h u) 0
  let hm : LatSite n halfL → ℝ := fun u => max (-h u) 0
  have hhp_nn : ∀ u, 0 ≤ hp u := fun u => le_max_right _ _
  have hhm_nn : ∀ u, 0 ≤ hm u := fun u => le_max_right _ _
  have hhp_bdd : ∀ u, hp u ≤ M := fun u => max_le ((le_abs_self _).trans (hh_bdd u)) hM
  have hhm_bdd : ∀ u, hm u ≤ M := fun u => max_le ((neg_le_abs _).trans (hh_bdd u)) hM
  have hhp_supp : ∀ u, hp u ≠ 0 → supNorm (sitePos n halfL u) ≤ R := fun u hu =>
    hh_supp u (fun h0 => hu (by simp [hp, h0]))
  have hhm_supp : ∀ u, hm u ≠ 0 → supNorm (sitePos n halfL u) ≤ R := fun u hu =>
    hh_supp u (fun h0 => hu (by simp [hm, h0]))
  have hsplit : ∀ φ : LatSite n halfL → ℝ,
      (mesh n) ^ 3 * ∑ u, h u * φ u =
      ((mesh n) ^ 3 * ∑ u, hp u * φ u) - ((mesh n) ^ 3 * ∑ u, hm u * φ u) := fun φ => by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun u _ => ?_
    have : h u = hp u - hm u := by
      dsimp [hp, hm]; rcases le_total 0 (h u) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    rw [this]; ring
  have hpow_le : ∀ a b : ℝ, (a - b) ^ (2 * p) ≤ (2 : ℝ) ^ (2 * p) * (a ^ (2 * p) + b ^ (2 * p)) := by
    intro a b
    have h1 : |a - b| ≤ 2 * max |a| |b| := by
      have := abs_sub a b
      linarith [le_max_left |a| |b|, le_max_right |a| |b|]
    have h2 : |a - b| ^ (2 * p) ≤ (2 * max |a| |b|) ^ (2 * p) :=
      pow_le_pow_left₀ (abs_nonneg _) h1 (2 * p)
    have heven : ∀ x : ℝ, |x| ^ (2 * p) = x ^ (2 * p) := fun x => by
      rw [pow_mul, pow_mul, sq_abs]
    rw [heven, mul_pow] at h2
    have hmax : (max |a| |b|) ^ (2 * p) ≤ a ^ (2 * p) + b ^ (2 * p) := by
      rcases le_total |a| |b| with hab | hab
      · rw [max_eq_right hab, heven]
        linarith [show 0 ≤ a ^ (2 * p) by rw [pow_mul]; positivity]
      · rw [max_eq_left hab, heven]
        linarith [show 0 ≤ b ^ (2 * p) by rw [pow_mul]; positivity]
    exact h2.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
  have hint_fn : ∀ w : LatSite n halfL → ℝ,
      Integrable (fun φ => ((mesh n) ^ 3 * ∑ u, w u * φ u) ^ (2 * p)) μ := fun w => by
    have h := LatticeBasics.latticeGibbsMeasure_integrable_smear_prod n halfL S.lam (S.b_c n)
      S.hlam (m := 2 * p) (fun _ => w)
    refine h.congr (Eventually.of_forall fun φ => ?_)
    simp [Finset.prod_const]
  have hbound_w : ∀ w : LatSite n halfL → ℝ,
      (∀ u, 0 ≤ w u) → (∀ u, w u ≤ M) → (∀ u, w u ≠ 0 → supNorm (sitePos n halfL u) ≤ R) →
      ∫ φ, ((mesh n) ^ 3 * ∑ u, w u * φ u) ^ (2 * p) ∂μ ≤
        (Nat.doubleFactorial (2 * p - 1) : ℝ) *
          (M ^ 2 * ((2 * (R + 1)) ^ 3 *
            ((hZ.C_Z / hZ.c_Z) * (2 * R + 1) ^ 2 + (2 * (2 * R + 1)) ^ 3 * (hZ.C_Z ^ 2 / hZ.c_Z)))) ^ p := by
    intro w hw_nn hw_bdd hw_supp
    have hwick := hH.wick_even n halfL hn (S.b_c n) p w hw_nn
    have hL2 := lattice_smear_L2_bound_weight hZ hn hR hM hRL hSnn hdiff w hw_nn hw_bdd hw_supp
    have hL2_nn : 0 ≤ ∫ φ, ((mesh n) ^ 3 * ∑ u, w u * φ u) ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    refine hwick.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine pow_le_pow_left₀ hL2_nn ?_ p
    linarith
  have hp_bd := hbound_w hp hhp_nn hhp_bdd hhp_supp
  have hm_bd := hbound_w hm hhm_nn hhm_bdd hhm_supp
  calc ∫ φ, ((mesh n) ^ 3 * ∑ u, h u * φ u) ^ (2 * p) ∂μ
      ≤ ∫ φ, (2 : ℝ) ^ (2 * p) * (((mesh n) ^ 3 * ∑ u, hp u * φ u) ^ (2 * p) +
          ((mesh n) ^ 3 * ∑ u, hm u * φ u) ^ (2 * p)) ∂μ := by
        refine integral_mono (hint_fn h) (((hint_fn hp).add (hint_fn hm)).const_mul _) fun φ => ?_
        rw [hsplit φ]; exact hpow_le _ _
    _ = (2 : ℝ) ^ (2 * p) * ((∫ φ, ((mesh n) ^ 3 * ∑ u, hp u * φ u) ^ (2 * p) ∂μ) +
          (∫ φ, ((mesh n) ^ 3 * ∑ u, hm u * φ u) ^ (2 * p) ∂μ)) := by
        rw [integral_const_mul, integral_add (hint_fn hp) (hint_fn hm)]
    _ ≤ (2 : ℝ) ^ (2 * p) * (2 * ((Nat.doubleFactorial (2 * p - 1) : ℝ) *
          (M ^ 2 * ((2 * (R + 1)) ^ 3 *
            ((hZ.C_Z / hZ.c_Z) * (2 * R + 1) ^ 2 + (2 * (2 * R + 1)) ^ 3 * (hZ.C_Z ^ 2 / hZ.c_Z)))) ^ p)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = (2 : ℝ) ^ (2 * p + 1) * (Nat.doubleFactorial (2 * p - 1) : ℝ) *
          (M ^ 2 * ((2 * (R + 1)) ^ 3 *
            ((hZ.C_Z / hZ.c_Z) * (2 * R + 1) ^ 2 + (2 * (2 * R + 1)) ^ 3 * (hZ.C_Z ^ 2 / hZ.c_Z)))) ^ p := by
        rw [pow_succ]; ring

/-- Lipschitz bound for any `f : RealTest` directly from its `(0, 1)` Schwartz seminorm. -/
private lemma realTest_lipschitz (f : RealTest) (x y : E3) :
    |f x - f y| ≤ SchwartzMap.seminorm ℝ 0 1 f * ‖x - y‖ := by
  have hdiff : ∀ z : E3, DifferentiableAt ℝ (f : E3 → ℝ) z := fun z =>
    (f.smooth 1).differentiable (by norm_num) z
  have hderiv : ∀ z : E3, ‖fderiv ℝ (f : E3 → ℝ) z‖ ≤ SchwartzMap.seminorm ℝ 0 1 f := fun z => by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    have h := SchwartzMap.le_seminorm ℝ 0 1 f z
    simpa only [pow_zero, one_mul] using h
  have hbound := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := (f : E3 → ℝ))
    (fun z _ => hdiff z) (fun z _ => hderiv z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using hbound

/-- Uniform sup bound for any `f : RealTest` from its `(0, 0)` Schwartz seminorm. -/
private lemma realTest_abs_le (f : RealTest) (x : E3) :
    |f x| ≤ SchwartzMap.seminorm ℝ 0 0 f := by
  have h := SchwartzMap.le_seminorm ℝ 0 0 f x
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h

/-- Riemann-sum approximation of the lattice smeared covariance by the continuum integral
with `S_cell`. -/
private lemma lattice_cov_riemann_approx (S : Phi4Data)
    (f h : RealTest) {R : ℝ} (hR : 1 ≤ R)
    (hf_supp : tsupport (f : E3 → ℝ) ⊆ cube R)
    (hh_supp : tsupport (h : E3 → ℝ) ⊆ cube R) :
    ∃ C_fh : ℝ, 0 ≤ C_fh ∧
      ∀ (n halfL : ℕ), 1 ≤ n →
        2 * R + 2 ≤ (evenSide halfL : ℝ) / 10 →
        (∀ u : LatSite n halfL, 0 ≤ S.S_lat n halfL u) →
        |(∫ φ, latticeSmear n halfL f φ * latticeSmear n halfL h φ
            ∂(latticeGibbsMeasure n halfL S.lam (S.b_c n))) -
          ∫ z in cube (2 * R + 2), (∫ x : E3, f x * h (x - z)) * S.S_cell n halfL z| ≤
          C_fh * mesh n * ∫ z in cube (2 * R + 2), S.S_cell n halfL z := by
  let Mf := SchwartzMap.seminorm ℝ 0 0 f
  let Mh := SchwartzMap.seminorm ℝ 0 0 h
  let Lf := SchwartzMap.seminorm ℝ 0 1 f
  let Lh := SchwartzMap.seminorm ℝ 0 1 h
  have hMf : 0 ≤ Mf := apply_nonneg _ _
  have hMh : 0 ≤ Mh := apply_nonneg _ _
  have hLf : 0 ≤ Lf := apply_nonneg _ _
  have hLh : 0 ≤ Lh := apply_nonneg _ _
  let C_fh : ℝ := (2 * (R + 2)) ^ 3 * ((Mf * Lh + Lf * Mh) * Real.sqrt 3)
  refine ⟨C_fh, by positivity, fun n halfL hn hRL hSnn => ?_⟩
  have ha : 0 < mesh n := LatticeBasics.mesh_pos n
  have ha1 : mesh n ≤ 1 := mesh_le_one n
  -- Step 1: rewrite lattice covariance via u, w = u - v
  let F_lat (w : LatSite n halfL) : ℝ :=
    (mesh n) ^ 3 * ∑ u : LatSite n halfL, f (sitePos n halfL u) * h (sitePos n halfL (u - w))
  let F_cont (z : E3) : ℝ := ∫ x : E3, f x * h (x - z)
  have hcov_eq :
      (∫ φ, latticeSmear n halfL f φ * latticeSmear n halfL h φ
        ∂(latticeGibbsMeasure n halfL S.lam (S.b_c n))) =
      (mesh n) ^ 3 * ∑ w : LatSite n halfL, F_lat w * S.S_lat n halfL w := by
    unfold latticeSmear
    rw [LatticeBasics.latticeSmear_cov_eq n halfL S.lam (S.b_c n) S.hlam
      (fun u => f (sitePos n halfL u)) (fun v => h (sitePos n halfL v))]
    have hswap :
        ∑ u : LatSite n halfL, ∑ v : LatSite n halfL,
          f (sitePos n halfL u) * h (sitePos n halfL v) * S.S_lat n halfL (u - v) =
        ∑ w : LatSite n halfL, ∑ u : LatSite n halfL,
          f (sitePos n halfL u) * h (sitePos n halfL (u - w)) * S.S_lat n halfL w := by
      have hinner : ∀ u : LatSite n halfL,
          ∑ v : LatSite n halfL,
            f (sitePos n halfL u) * h (sitePos n halfL v) * S.S_lat n halfL (u - v) =
          ∑ w : LatSite n halfL,
            f (sitePos n halfL u) * h (sitePos n halfL (u - w)) * S.S_lat n halfL w := fun u => by
        let e : LatSite n halfL ≃ LatSite n halfL :=
          { toFun := fun v => u - v
            invFun := fun w => u - w
            left_inv := fun v => by simp
            right_inv := fun w => by simp }
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp [e]
      simp_rw [hinner]
      exact Finset.sum_comm
    unfold Phi4Data.S_lat at hswap ⊢
    rw [hswap]
    dsimp only [F_lat]
    rw [show (mesh n) ^ 6 = (mesh n) ^ 3 * (mesh n) ^ 3 by ring, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_mul, mul_assoc]
  -- Useful finite index sets
  let U₁ : Finset (LatSite n halfL) :=
    Finset.univ.filter fun u => supNorm (sitePos n halfL u) ≤ R + 1
  let W₂ : Finset (LatSite n halfL) :=
    Finset.univ.filter fun w => supNorm (sitePos n halfL w) ≤ 2 * R + 1
  have hopen_sub : ∀ {r : ℝ} {u : LatSite n halfL},
      supNorm (sitePos n halfL u) ≤ r → openCell n halfL u ⊆ cube (r + 1) := by
    intro r u hu x hx
    have hcoord : ∀ i : Fin 3, |x i| ≤ r + 1 := fun i => by
      have h1 := openCell_mem_abs_sub hx i
      have h2 : |sitePos n halfL u i| ≤ r := by
        have : |sitePos n halfL u i| ≤ supNorm (sitePos n halfL u) := by
          unfold supNorm; fin_cases i
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        exact this.trans hu
      have htri := abs_sub_le (x i) (sitePos n halfL u i) 0
      simp only [sub_zero] at htri
      linarith
    exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))
  have hpos_of_mem_openCell : ∀ {r : ℝ} {u : LatSite n halfL} {x : E3},
      x ∈ cube r → x ∈ openCell n halfL u → supNorm (sitePos n halfL u) ≤ r + 1 := by
    intro r u x hxR hxu
    have hcoord : ∀ i : Fin 3, |sitePos n halfL u i| ≤ r + 1 := fun i => by
      have h1 := openCell_mem_abs_sub hxu i
      have h2 : |x i| ≤ r := by
        have : |x i| ≤ supNorm x := by
          unfold supNorm; fin_cases i
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        exact this.trans hxR
      have htri := abs_sub_le (sitePos n halfL u i) (x i) 0
      simp only [sub_zero] at htri
      rw [abs_sub_comm (sitePos n halfL u i)] at htri
      linarith
    exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))
  -- Volume bound on U₁
  have hcard_U₁ : (mesh n) ^ 3 * (U₁.card : ℝ) ≤ (2 * (R + 2)) ^ 3 := by
    have hdisj : Set.PairwiseDisjoint (U₁ : Set (LatSite n halfL)) (openCell n halfL) :=
      fun u _ v _ huv => openCell_pairwise_disjoint n halfL huv
    have hsub : ⋃ u ∈ U₁, openCell n halfL u ⊆ cube (R + 2) :=
      Set.iUnion₂_subset fun u hu => by
        have := hopen_sub (Finset.mem_filter.mp hu).2
        rwa [show R + 1 + 1 = R + 2 by ring] at this
    have hvol := measure_mono (μ := volume) hsub
    rw [measure_biUnion_finset hdisj (fun u _ => openCell_measurableSet n halfL u)] at hvol
    simp_rw [openCell_volume] at hvol
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Analysis3D.cube_volume (by linarith)] at hvol
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
    linarith
  -- Support of F_lat lies in W₂
  have hFlat_zero : ∀ w : LatSite n halfL, w ∉ W₂ → F_lat w = 0 := by
    intro w hw
    dsimp only [F_lat]
    suffices hsum : ∑ u : LatSite n halfL, f (sitePos n halfL u) * h (sitePos n halfL (u - w)) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_contra hne
    have hfu : f (sitePos n halfL u) ≠ 0 := left_ne_zero_of_mul hne
    have hhv : h (sitePos n halfL (u - w)) ≠ 0 := right_ne_zero_of_mul hne
    have huR : supNorm (sitePos n halfL u) ≤ R := hf_supp (subset_tsupport _ hfu)
    have hvR : supNorm (sitePos n halfL (u - w)) ≤ R := hh_supp (subset_tsupport _ hhv)
    have hRL4 : R < (evenSide halfL : ℝ) / 4 := by linarith
    have hw_eq : u - (u - w) = w := by simp
    have hpos_w := sitePos_sub_of_supNorm_lt n halfL u (u - w) (huR.trans_lt hRL4) (hvR.trans_lt hRL4)
    rw [hw_eq] at hpos_w
    apply hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    rw [hpos_w]
    have hcoord : ∀ i : Fin 3, |(sitePos n halfL u - sitePos n halfL (u - w)) i| ≤ 2 * R + 1 := fun i => by
      rw [PiLp.sub_apply]
      have h1 : |sitePos n halfL u i| ≤ R := by
        have : |sitePos n halfL u i| ≤ supNorm (sitePos n halfL u) := by
          unfold supNorm; fin_cases i
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        exact this.trans huR
      have h2 : |sitePos n halfL (u - w) i| ≤ R := by
        have : |sitePos n halfL (u - w) i| ≤ supNorm (sitePos n halfL (u - w)) := by
          unfold supNorm; fin_cases i
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        exact this.trans hvR
      have := abs_sub (sitePos n halfL u i) (sitePos n halfL (u - w) i)
      linarith
    exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))
  -- Support of F_cont lies in cube (2 * R)
  have hFcont_zero : ∀ z : E3, z ∉ cube (2 * R) → F_cont z = 0 := by
    intro z hz
    dsimp only [F_cont]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    by_contra hne
    have hfx : f x ≠ 0 := left_ne_zero_of_mul hne
    have hhz : h (x - z) ≠ 0 := right_ne_zero_of_mul hne
    have hxR : supNorm x ≤ R := hf_supp (subset_tsupport _ hfx)
    have hxzR : supNorm (x - z) ≤ R := hh_supp (subset_tsupport _ hhz)
    apply hz
    have hcoord : ∀ i : Fin 3, |z i| ≤ 2 * R := fun i => by
      have h1 : |x i| ≤ R := by
        have : |x i| ≤ supNorm x := by
          unfold supNorm; fin_cases i
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        exact this.trans hxR
      have h2 : |x i - z i| ≤ R := by
        have : |(x - z) i| ≤ supNorm (x - z) := by
          unfold supNorm; fin_cases i
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        simpa [PiLp.sub_apply] using this.trans hxzR
      have htri := abs_sub_le (x i) (x i - z i) 0
      simp only [sub_sub_cancel, sub_zero] at htri
      have htri2 := abs_sub (x i) (x i - z i)
      rw [sub_sub_cancel] at htri2
      linarith
    exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))
  -- Pointwise error bound for w ∈ W₂ and z ∈ openCell n halfL w
  have hpt_err : ∀ w ∈ W₂, ∀ z ∈ openCell n halfL w, |F_cont z - F_lat w| ≤ C_fh * mesh n := by
    intro w hw z hz
    have hwR : supNorm (sitePos n halfL w) ≤ 2 * R + 1 := (Finset.mem_filter.mp hw).2
    -- Express F_cont z as sum over u ∈ U₁ of ∫_{openCell u} f x * h (x - z)
    have hint_g : Integrable (fun x : E3 => f x * h (x - z)) volume := by
      have h1 := f.integrable (μ := volume)
      refine (h1.abs.const_mul Mh).mono'
        ((f.continuous.mul (h.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm Mh]
      exact mul_le_mul_of_nonneg_left (realTest_abs_le h _) (abs_nonneg _)
    have hU₁_cover : volume (cube R \ ⋃ u ∈ U₁, openCell n halfL u) = 0 := by
      have hsub : cube R \ ⋃ u ∈ U₁, openCell n halfL u ⊆
          cube R \ ⋃ u : LatSite n halfL, openCell n halfL u := by
        intro x ⟨hxR, hxnot⟩
        refine ⟨hxR, fun hmem => hxnot ?_⟩
        obtain ⟨u, hxu⟩ := Set.mem_iUnion.mp hmem
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpos_of_mem_openCell hxR hxu⟩) hxu
      exact measure_mono_null hsub (cube_sdiff_iUnion_openCell_null (by linarith))
    have hFcont_eq : F_cont z = ∑ u ∈ U₁, ∫ x in openCell n halfL u, f x * h (x - z) := by
      dsimp only [F_cont]
      have hcompl : ∀ᵐ x : E3 ∂volume, x ∉ (⋃ u ∈ U₁, openCell n halfL u) → f x * h (x - z) = 0 := by
        have hnull : ∀ᵐ x : E3 ∂volume, x ∉ cube R \ ⋃ u ∈ U₁, openCell n halfL u :=
          compl_mem_ae_iff.mpr (by simpa using hU₁_cover)
        filter_upwards [hnull] with x hx hxnot
        have hxnotR : x ∉ cube R := fun hR' => hx ⟨hR', hxnot⟩
        have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hxnotR (hf_supp hm))
        simp [hf0]
      rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hcompl,
        integral_biUnion_finset U₁ (fun u _ => openCell_measurableSet n halfL u)
          (fun u _ v _ huv => openCell_pairwise_disjoint n halfL huv)
          (fun u _ => hint_g.integrableOn)]
    have hFlat_eq : F_lat w = ∑ u ∈ U₁, ∫ _x in openCell n halfL u,
        f (sitePos n halfL u) * h (sitePos n halfL (u - w)) := by
      have hsubU : ∑ u : LatSite n halfL, f (sitePos n halfL u) * h (sitePos n halfL (u - w)) =
          ∑ u ∈ U₁, f (sitePos n halfL u) * h (sitePos n halfL (u - w)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ U₁) fun u _ hu => ?_
        have hf0 : f (sitePos n halfL u) = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun hm => hu ?_
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (hf_supp hm).trans (by linarith)⟩
        simp [hf0]
      dsimp only [F_lat]
      rw [hsubU, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [setIntegral_const, Measure.real_def, openCell_volume,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    rw [hFcont_eq, hFlat_eq, ← Finset.sum_sub_distrib]
    have hterm_le : ∀ u ∈ U₁,
        |(∫ x in openCell n halfL u, f x * h (x - z)) -
          (∫ _x in openCell n halfL u, f (sitePos n halfL u) * h (sitePos n halfL (u - w)))| ≤
        (mesh n) ^ 3 * (((Mf * Lh + Lf * Mh) * Real.sqrt 3) * mesh n) := by
      intro u hu
      have huR : supNorm (sitePos n halfL u) ≤ R + 1 := (Finset.mem_filter.mp hu).2
      have hpos_uw : sitePos n halfL (u - w) = sitePos n halfL u - sitePos n halfL w :=
        sitePos_sub_of_supNorm_lt n halfL u w (by linarith) (by linarith)
      haveI : IsFiniteMeasure (volume.restrict (openCell n halfL u)) :=
        ⟨by rw [Measure.restrict_apply_univ, openCell_volume]; exact ENNReal.ofReal_lt_top⟩
      rw [← integral_sub hint_g.integrableOn (integrable_const _)]
      calc |∫ x in openCell n halfL u,
              (f x * h (x - z) - f (sitePos n halfL u) * h (sitePos n halfL (u - w)))|
          ≤ ∫ x in openCell n halfL u,
              |f x * h (x - z) - f (sitePos n halfL u) * h (sitePos n halfL (u - w))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _x in openCell n halfL u, (((Mf * Lh + Lf * Mh) * Real.sqrt 3) * mesh n) := by
            refine setIntegral_mono_on (hint_g.integrableOn.sub (integrable_const _)).abs
              (integrable_const _) (openCell_measurableSet n halfL u) fun x hx => ?_
            have hxu_norm : ‖x - sitePos n halfL u‖ ≤ Real.sqrt 3 * (mesh n / 2) := by
              refine (Analysis3D.norm_le_sqrt_three_mul_supNorm _).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
              exact max_le (openCell_mem_abs_sub hx 0).le
                (max_le (openCell_mem_abs_sub hx 1).le (openCell_mem_abs_sub hx 2).le)
            have hzw_norm : ‖z - sitePos n halfL w‖ ≤ Real.sqrt 3 * (mesh n / 2) := by
              refine (Analysis3D.norm_le_sqrt_three_mul_supNorm _).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
              exact max_le (openCell_mem_abs_sub hz 0).le
                (max_le (openCell_mem_abs_sub hz 1).le (openCell_mem_abs_sub hz 2).le)
            have hxz_norm : ‖(x - z) - sitePos n halfL (u - w)‖ ≤ Real.sqrt 3 * mesh n := by
              rw [hpos_uw]
              have heq : (x - z) - (sitePos n halfL u - sitePos n halfL w) =
                  (x - sitePos n halfL u) - (z - sitePos n halfL w) := by abel
              rw [heq]
              calc ‖(x - sitePos n halfL u) - (z - sitePos n halfL w)‖
                  ≤ ‖x - sitePos n halfL u‖ + ‖z - sitePos n halfL w‖ := norm_sub_le _ _
                _ ≤ Real.sqrt 3 * (mesh n / 2) + Real.sqrt 3 * (mesh n / 2) :=
                    add_le_add hxu_norm hzw_norm
                _ = Real.sqrt 3 * mesh n := by ring
            have hdiff_id :
                f x * h (x - z) - f (sitePos n halfL u) * h (sitePos n halfL (u - w)) =
                f x * (h (x - z) - h (sitePos n halfL (u - w))) +
                  (f x - f (sitePos n halfL u)) * h (sitePos n halfL (u - w)) := by ring
            rw [hdiff_id]
            have h1 := realTest_abs_le f x
            have h2 := realTest_lipschitz h (x - z) (sitePos n halfL (u - w))
            have h3 := realTest_lipschitz f x (sitePos n halfL u)
            have h4 := realTest_abs_le h (sitePos n halfL (u - w))
            calc |f x * (h (x - z) - h (sitePos n halfL (u - w))) +
                    (f x - f (sitePos n halfL u)) * h (sitePos n halfL (u - w))|
                ≤ |f x| * |h (x - z) - h (sitePos n halfL (u - w))| +
                    |f x - f (sitePos n halfL u)| * |h (sitePos n halfL (u - w))| := by
                  simpa [abs_mul] using abs_add_le
                    (f x * (h (x - z) - h (sitePos n halfL (u - w))))
                    ((f x - f (sitePos n halfL u)) * h (sitePos n halfL (u - w)))
              _ ≤ Mf * (Lh * (Real.sqrt 3 * mesh n)) +
                    (Lf * (Real.sqrt 3 * (mesh n / 2))) * Mh := by
                  refine add_le_add ?_ ?_
                  · exact mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left hxz_norm hLh))
                      (abs_nonneg _) hMf
                  · exact mul_le_mul (h3.trans (mul_le_mul_of_nonneg_left hxu_norm hLf)) h4
                      (abs_nonneg _) (by positivity)
              _ ≤ (Mf * Lh + Lf * Mh) * Real.sqrt 3 * mesh n := by
                  have hnn : 0 ≤ Lf * Mh * Real.sqrt 3 * mesh n := by positivity
                  linarith
        _ = (mesh n) ^ 3 * (((Mf * Lh + Lf * Mh) * Real.sqrt 3) * mesh n) := by
            rw [setIntegral_const, Measure.real_def, openCell_volume,
              ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    calc |∑ u ∈ U₁, ((∫ x in openCell n halfL u, f x * h (x - z)) -
            (∫ _x in openCell n halfL u, f (sitePos n halfL u) * h (sitePos n halfL (u - w))))|
        ≤ ∑ u ∈ U₁, |(∫ x in openCell n halfL u, f x * h (x - z)) -
            (∫ _x in openCell n halfL u, f (sitePos n halfL u) * h (sitePos n halfL (u - w)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ U₁, ((mesh n) ^ 3 * (((Mf * Lh + Lf * Mh) * Real.sqrt 3) * mesh n)) :=
          Finset.sum_le_sum hterm_le
      _ = ((mesh n) ^ 3 * (U₁.card : ℝ)) * (((Mf * Lh + Lf * Mh) * Real.sqrt 3) * mesh n) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * (R + 2)) ^ 3 * (((Mf * Lh + Lf * Mh) * Real.sqrt 3) * mesh n) :=
          mul_le_mul_of_nonneg_right hcard_U₁ (by positivity)
      _ = C_fh * mesh n := by dsimp [C_fh]; ring
  -- Step 2: integrate over W₂
  have hFcont_cont : Continuous F_cont := by
    refine continuous_of_dominated (bound := fun x => |f x| * Mh) ?_ ?_ ?_ ?_
    · intro z
      exact (f.continuous.mul (h.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
    · intro z
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (realTest_abs_le h _) (abs_nonneg _)
    · exact f.integrable.abs.mul_const Mh
    · exact Eventually.of_forall fun x =>
        continuous_const.mul (h.continuous.comp (continuous_const.sub continuous_id))
  have hW₂_sub : ∀ w ∈ W₂, openCell n halfL w ⊆ cube (2 * R + 2) := fun w hw => by
    have := hopen_sub (Finset.mem_filter.mp hw).2
    rwa [show 2 * R + 1 + 1 = 2 * R + 2 by ring] at this
  have hW₂_cover : volume (cube (2 * R) \ ⋃ w ∈ W₂, openCell n halfL w) = 0 := by
    have hsub : cube (2 * R) \ ⋃ w ∈ W₂, openCell n halfL w ⊆
        cube (2 * R) \ ⋃ w : LatSite n halfL, openCell n halfL w := by
      intro z ⟨hzR, hznot⟩
      refine ⟨hzR, fun hmem => hznot ?_⟩
      obtain ⟨w, hzw⟩ := Set.mem_iUnion.mp hmem
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hpos_of_mem_openCell hzR hzw⟩) hzw
    exact measure_mono_null hsub (cube_sdiff_iUnion_openCell_null (by linarith))
  haveI := isFiniteMeasure_cube (2 * R + 2)
  have hS_int : IntegrableOn (S.S_cell n halfL) (cube (2 * R + 2)) volume :=
    (S_cell_memLp_cube S n halfL (2 * R + 2)).integrable one_le_two
  have hFS_int : IntegrableOn (fun z => F_cont z * S.S_cell n halfL z) (cube (2 * R + 2)) volume := by
    have hFc_bdd : ∃ M : ℝ, ∀ z ∈ cube (2 * R + 2), |F_cont z| ≤ M := by
      obtain ⟨M, hM⟩ := (Analysis3D.cube_isCompact (2 * R + 2)).exists_bound_of_continuousOn
        hFcont_cont.continuousOn
      exact ⟨M, fun z hz => by simpa [Real.norm_eq_abs] using hM z hz⟩
    obtain ⟨M, hM⟩ := hFc_bdd
    refine (hS_int.abs.const_mul M).mono'
      (hFcont_cont.aestronglyMeasurable.mul
        (cellFillTorus_measurable n halfL (S.S_lat n halfL)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (Analysis3D.cube_measurableSet (2 * R + 2))] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM z hz) (abs_nonneg _)
  have hrhs_eq : ∫ z in cube (2 * R + 2), F_cont z * S.S_cell n halfL z =
      ∑ w ∈ W₂, ∫ z in openCell n halfL w, F_cont z * S.S_cell n halfL z := by
    have h1 : ∫ z in cube (2 * R + 2), F_cont z * S.S_cell n halfL z =
        ∫ z in ⋃ w ∈ W₂, openCell n halfL w, F_cont z * S.S_cell n halfL z := by
      have hsub : ⋃ w ∈ W₂, openCell n halfL w ⊆ cube (2 * R + 2) := Set.iUnion₂_subset hW₂_sub
      rw [← integral_indicator (Analysis3D.cube_measurableSet (2 * R + 2)),
        ← integral_indicator (Finset.measurableSet_biUnion W₂ fun w _ => openCell_measurableSet n halfL w)]
      refine integral_congr_ae ?_
      have hnull : ∀ᵐ z : E3 ∂volume, z ∉ cube (2 * R) \ ⋃ w ∈ W₂, openCell n halfL w :=
        compl_mem_ae_iff.mpr (by simpa using hW₂_cover)
      filter_upwards [hnull] with z hz
      by_cases hmem : z ∈ ⋃ w ∈ W₂, openCell n halfL w
      · rw [Set.indicator_of_mem (hsub hmem), Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        have hnot2R : z ∉ cube (2 * R) := fun h2R => hz ⟨h2R, hmem⟩
        have h0 : F_cont z = 0 := hFcont_zero z hnot2R
        by_cases hmem2 : z ∈ cube (2 * R + 2)
        · rw [Set.indicator_of_mem hmem2, h0, zero_mul]
        · rw [Set.indicator_of_notMem hmem2]
    rw [h1, integral_biUnion_finset W₂ (fun w _ => openCell_measurableSet n halfL w)
      (fun u _ v _ huv => openCell_pairwise_disjoint n halfL huv)
      (fun w hw => hFS_int.mono_set (hW₂_sub w hw))]
  have hlhs_eq : (mesh n) ^ 3 * ∑ w : LatSite n halfL, F_lat w * S.S_lat n halfL w =
      ∑ w ∈ W₂, ∫ z in openCell n halfL w, F_lat w * S.S_cell n halfL z := by
    have hsubW : ∑ w : LatSite n halfL, F_lat w * S.S_lat n halfL w =
        ∑ w ∈ W₂, F_lat w * S.S_lat n halfL w := by
      symm
      refine Finset.sum_subset (Finset.subset_univ W₂) fun w _ hw => by
        rw [hFlat_zero w hw, zero_mul]
    rw [hsubW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold Phi4Data.S_cell
    rw [setIntegral_congr_fun (openCell_measurableSet n halfL w) (fun z hz => by
      rw [openCell_mem_cellFillTorus hz (S.S_lat n halfL)]),
      setIntegral_const, Measure.real_def, openCell_volume,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [hcov_eq, hlhs_eq, hrhs_eq, ← Finset.sum_sub_distrib]
  calc |∑ w ∈ W₂, ((∫ z in openCell n halfL w, F_lat w * S.S_cell n halfL z) -
          (∫ z in openCell n halfL w, F_cont z * S.S_cell n halfL z))|
      ≤ ∑ w ∈ W₂, |(∫ z in openCell n halfL w, F_lat w * S.S_cell n halfL z) -
          (∫ z in openCell n halfL w, F_cont z * S.S_cell n halfL z)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ W₂, ∫ z in openCell n halfL w, (C_fh * mesh n) * S.S_cell n halfL z := by
        refine Finset.sum_le_sum fun w hw => ?_
        have h1 : IntegrableOn (fun z => F_lat w * S.S_cell n halfL z) (openCell n halfL w) volume :=
          (hS_int.mono_set (hW₂_sub w hw)).const_mul _
        have h2 : IntegrableOn (fun z => F_cont z * S.S_cell n halfL z) (openCell n halfL w) volume :=
          hFS_int.mono_set (hW₂_sub w hw)
        rw [← integral_sub h1 h2]
        calc |∫ z in openCell n halfL w, (F_lat w * S.S_cell n halfL z - F_cont z * S.S_cell n halfL z)|
            ≤ ∫ z in openCell n halfL w, |F_lat w * S.S_cell n halfL z - F_cont z * S.S_cell n halfL z| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ z in openCell n halfL w, (C_fh * mesh n) * S.S_cell n halfL z := by
              refine setIntegral_mono_on (h1.sub h2).abs ((hS_int.mono_set (hW₂_sub w hw)).const_mul _)
                (openCell_measurableSet n halfL w) fun z hz => ?_
              have hS_nn : 0 ≤ S.S_cell n halfL z := hSnn _
              rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg hS_nn]
              exact mul_le_mul_of_nonneg_right (hpt_err w hw z hz) hS_nn
    _ = (C_fh * mesh n) * ∑ w ∈ W₂, ∫ z in openCell n halfL w, S.S_cell n halfL z := by
        simp_rw [integral_const_mul, ← Finset.mul_sum]
    _ = (C_fh * mesh n) * ∫ z in ⋃ w ∈ W₂, openCell n halfL w, S.S_cell n halfL z := by
        rw [integral_biUnion_finset W₂ (fun w _ => openCell_measurableSet n halfL w)
          (fun u _ v _ huv => openCell_pairwise_disjoint n halfL huv)
          (fun w hw => hS_int.mono_set (hW₂_sub w hw))]
    _ ≤ C_fh * mesh n * ∫ z in cube (2 * R + 2), S.S_cell n halfL z := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact setIntegral_mono_set hS_int (Eventually.of_forall fun _ => hSnn _)
          (Eventually.of_forall (Set.iUnion₂_subset hW₂_sub))

/-! ### Block 2: Stage A — Density transfer and polynomial moment passage -/

private lemma latticeAction_continuous' (n halfL : ℕ) (lam b : ℝ) :
    Continuous (latticeAction n halfL lam b) := by
  unfold latticeAction; fun_prop

private lemma latticeGibbsMeasure_integral_eq (n halfL : ℕ) (lam b : ℝ) (hlam : 0 < lam)
    (F : (LatSite n halfL → ℝ) → ℝ) :
    ∫ φ, F φ ∂(latticeGibbsMeasure n halfL lam b) =
      (latticePartition n halfL lam b).toReal⁻¹ *
        ∫ φ : LatSite n halfL → ℝ, F φ * Real.exp (-latticeAction n halfL lam b φ) ∂volume := by
  have hw_meas : Measurable (latticeWeight n halfL lam b) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp (latticeAction_continuous' n halfL lam b).neg).measurable)
  unfold latticeGibbsMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  simp [latticeWeight, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]

private lemma integrable_exp_neg_latticeAction (n halfL : ℕ) (lam b : ℝ) (hlam : 0 < lam) :
    Integrable (fun φ : LatSite n halfL → ℝ => Real.exp (-latticeAction n halfL lam b φ)) volume := by
  have htop := (LatticeBasics.latticePartition_pos_and_ne_top n halfL lam b hlam).2
  refine ⟨(Real.continuous_exp.comp (latticeAction_continuous' n halfL lam b).neg).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have heq : (∫⁻ φ, ‖Real.exp (-latticeAction n halfL lam b φ)‖ₑ) =
      latticePartition n halfL lam b := by
    unfold latticePartition latticeWeight
    refine lintegral_congr fun φ => ?_
    rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
  rw [heq]
  exact lt_top_iff_ne_top.mpr htop

/-- Weak mesh transfer at `b_c(n)` to `S.torusLaw k S.mu_c` via `l2_density_convergence`. -/
lemma gibbs_density_transfer (S : Phi4Data) (hG : Goel287Inputs S)
    (k : ℕ) (hk : hG.k_min ≤ k) (d : ℕ) (f : Fin d → RealTest)
    (hsupp : ∀ i, HasCompactSupport (f i : E3 → ℝ) ∧
      tsupport (f i : E3 → ℝ) ⊆ cube ((evenSide (dyadicHalf k) : ℝ) / 4))
    (Φ : BoundedContinuousFunction (Fin d → ℝ) ℝ) :
    Tendsto
      (fun n =>
        ∫ φ, Φ (fun i => latticeSmear n (dyadicHalf k) (f i) φ)
          ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (S.b_c n)))
      atTop (𝓝 (∫ ξ, Φ (fun i => ξ (f i)) ∂(S.torusLaw k S.mu_c).toMeasure)) := by
  have hmesh := hG.mesh_limit_torus k hk S.mu_c d f hsupp Φ
  have hl2 := hG.l2_density_convergence k hk
  set hL := dyadicHalf k
  -- Show |E_{μ_d}[Φ] - E_{μ_c}[Φ]| ≤ ‖Φ‖ * √(∫ (ρ - 1)^2 ∂μ_c) → 0
  have hdiff_zero : Tendsto (fun n =>
      (∫ φ, Φ (fun i => latticeSmear n hL (f i) φ)
        ∂(latticeGibbsMeasure n hL S.lam (S.b_c n))) -
      (∫ φ, Φ (fun i => latticeSmear n hL (f i) φ)
        ∂(latticeGibbsMeasure n hL S.lam (1 + S.mu_c + S.B_a n)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => ‖Φ‖ * Real.sqrt (
      let μ := latticeGibbsMeasure n hL S.lam (1 + S.mu_c + S.B_a n)
      let Z_d := (latticePartition n hL S.lam (S.b_c n)).toReal
      let Z_c := (latticePartition n hL S.lam (1 + S.mu_c + S.B_a n)).toReal
      let ρ (φ : LatSite n hL → ℝ) :=
        (Z_c / Z_d) * Real.exp
          (-((S.d_a n - S.mu_c) / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2)
      ∫ φ, (ρ φ - 1) ^ 2 ∂μ)) ?_ ?_
    · intro n
      set μ_c := latticeGibbsMeasure n hL S.lam (1 + S.mu_c + S.B_a n)
      set μ_d := latticeGibbsMeasure n hL S.lam (S.b_c n)
      haveI : IsProbabilityMeasure μ_c :=
        LatticeBasics.latticeGibbsMeasure_isProbabilityMeasure n hL S.lam _ S.hlam
      set Z_d := (latticePartition n hL S.lam (S.b_c n)).toReal
      set Z_c := (latticePartition n hL S.lam (1 + S.mu_c + S.B_a n)).toReal
      have hZc_pos : 0 < Z_c :=
        ENNReal.toReal_pos
          (LatticeBasics.latticePartition_pos_and_ne_top n hL S.lam _ S.hlam).1.ne'
          (LatticeBasics.latticePartition_pos_and_ne_top n hL S.lam _ S.hlam).2
      have hZd_pos : 0 < Z_d :=
        ENNReal.toReal_pos
          (LatticeBasics.latticePartition_pos_and_ne_top n hL S.lam _ S.hlam).1.ne'
          (LatticeBasics.latticePartition_pos_and_ne_top n hL S.lam _ S.hlam).2
      let ρ (φ : LatSite n hL → ℝ) : ℝ :=
        (Z_c / Z_d) * Real.exp (-((S.d_a n - S.mu_c) / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2)
      let Y (φ : LatSite n hL → ℝ) : ℝ := Φ (fun i => latticeSmear n hL (f i) φ)
      have hY_cont : Continuous Y :=
        Φ.continuous.comp (continuous_pi fun i => by unfold latticeSmear; fun_prop)
      have hρ_cont : Continuous ρ := by dsimp [ρ]; fun_prop
      have hact_diff : ∀ φ : LatSite n hL → ℝ,
          -latticeAction n hL S.lam (S.b_c n) φ =
          -((S.d_a n - S.mu_c) / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2 +
            (-latticeAction n hL S.lam (1 + S.mu_c + S.B_a n) φ) := fun φ => by
        unfold latticeAction Phi4Data.d_a
        have hsum : (mesh n) ^ 3 * ∑ x : LatSite n hL, (S.lam * (φ x) ^ 4 + (S.b_c n / 2) * (φ x) ^ 2) =
            ((S.b_c n - 1 - S.B_a n - S.mu_c) / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2 +
              (mesh n) ^ 3 * ∑ x : LatSite n hL,
                (S.lam * (φ x) ^ 4 + ((1 + S.mu_c + S.B_a n) / 2) * (φ x) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hsum]; ring
      have hRN : ∫ φ, Y φ ∂μ_d = ∫ φ, Y φ * ρ φ ∂μ_c := by
        rw [latticeGibbsMeasure_integral_eq n hL S.lam (S.b_c n) S.hlam Y,
          latticeGibbsMeasure_integral_eq n hL S.lam (1 + S.mu_c + S.B_a n) S.hlam (fun φ => Y φ * ρ φ)]
        have hpt : ∀ φ, Y φ * ρ φ * Real.exp (-latticeAction n hL S.lam (1 + S.mu_c + S.B_a n) φ) =
            (Z_c / Z_d) * (Y φ * Real.exp (-latticeAction n hL S.lam (S.b_c n) φ)) := fun φ => by
          dsimp [ρ]
          rw [hact_diff φ, Real.exp_add]
          ring
        simp_rw [hpt, integral_const_mul]
        change Z_d⁻¹ * _ = Z_c⁻¹ * _
        field_simp [hZc_pos.ne', hZd_pos.ne']
      -- Integrability of ρ and ρ^2 under μ_c
      have hint_gibbs : ∀ (g : (LatSite n hL → ℝ) → ℝ),
          Integrable (fun φ => g φ * Real.exp (-latticeAction n hL S.lam (1 + S.mu_c + S.B_a n) φ)) volume →
          Integrable g μ_c := fun g hg => by
        have hw_meas : Measurable (latticeWeight n hL S.lam (1 + S.mu_c + S.B_a n)) :=
          ENNReal.measurable_ofReal.comp
            ((Real.continuous_exp.comp (latticeAction_continuous' n hL S.lam _).neg).measurable)
        have hwd : Integrable g (volume.withDensity (latticeWeight n hL S.lam (1 + S.mu_c + S.B_a n))) := by
          rw [integrable_withDensity_iff_integrable_smul₀' hw_meas.aemeasurable
            (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
          refine hg.congr (Eventually.of_forall fun φ => ?_)
          simp [latticeWeight, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
        exact hwd.smul_measure (ENNReal.inv_ne_top.mpr
          (LatticeBasics.latticePartition_pos_and_ne_top n hL S.lam _ S.hlam).1.ne')
      have hρ_int : Integrable ρ μ_c := by
        apply hint_gibbs
        have h1 := (integrable_exp_neg_latticeAction n hL S.lam (S.b_c n) S.hlam).const_mul (Z_c / Z_d)
        refine h1.congr (Eventually.of_forall fun φ => ?_)
        dsimp [ρ]; rw [hact_diff φ, Real.exp_add]; ring
      have hρ2_int : Integrable (fun φ => (ρ φ) ^ 2) μ_c := by
        apply hint_gibbs
        let b' : ℝ := 2 * S.b_c n - (1 + S.mu_c + S.B_a n)
        have h1 := (integrable_exp_neg_latticeAction n hL S.lam b' S.hlam).const_mul ((Z_c / Z_d) ^ 2)
        refine h1.congr (Eventually.of_forall fun φ => ?_)
        have hact2 : -latticeAction n hL S.lam b' φ =
            2 * (-((S.d_a n - S.mu_c) / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2) +
              (-latticeAction n hL S.lam (1 + S.mu_c + S.B_a n) φ) := by
          unfold latticeAction Phi4Data.d_a b'
          have hsum : (mesh n) ^ 3 * ∑ x : LatSite n hL,
              (S.lam * (φ x) ^ 4 + ((2 * S.b_c n - (1 + S.mu_c + S.B_a n)) / 2) * (φ x) ^ 2) =
              2 * (((S.b_c n - 1 - S.B_a n - S.mu_c) / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2) +
                (mesh n) ^ 3 * ∑ x : LatSite n hL,
                  (S.lam * (φ x) ^ 4 + ((1 + S.mu_c + S.B_a n) / 2) * (φ x) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          linarith
        dsimp [ρ]
        rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_assoc, ← Real.exp_add, ← hact2]
      have hY_int : Integrable Y μ_c :=
        (integrable_const ‖Φ‖).mono' hY_cont.aestronglyMeasurable
          (Eventually.of_forall fun φ => Φ.norm_coe_le_norm _)
      have hYρ_int : Integrable (fun φ => Y φ * ρ φ) μ_c := by
        refine (hρ_int.abs.const_mul ‖Φ‖).mono' (hY_cont.mul hρ_cont).aestronglyMeasurable
          (Eventually.of_forall fun φ => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using Φ.norm_coe_le_norm _) (abs_nonneg _)
      have hsub_int : Integrable (fun φ => (ρ φ - 1) ^ 2) μ_c := by
        have h1 : (fun φ => (ρ φ - 1) ^ 2) = fun φ => (ρ φ) ^ 2 - 2 * ρ φ + 1 := by
          funext φ; ring
        rw [h1]
        exact (hρ2_int.sub (hρ_int.const_mul 2)).add (integrable_const 1)
      have hcs : ∫ φ, |ρ φ - 1| ∂μ_c ≤ Real.sqrt (∫ φ, (ρ φ - 1) ^ 2 ∂μ_c) := by
        set c := ∫ φ, |ρ φ - 1| ∂μ_c
        have hsq_nn : 0 ≤ ∫ φ, (|ρ φ - 1| - c) ^ 2 ∂μ_c := integral_nonneg fun _ => sq_nonneg _
        have habs_int : Integrable (fun φ => |ρ φ - 1|) μ_c := (hρ_int.sub (integrable_const 1)).abs
        have h2c_int : Integrable (fun φ => 2 * c * |ρ φ - 1|) μ_c := habs_int.const_mul (2 * c)
        have hdiff_int : Integrable (fun φ => (ρ φ - 1) ^ 2 - 2 * c * |ρ φ - 1|) μ_c :=
          hsub_int.sub h2c_int
        have hcalc : ∫ φ, (|ρ φ - 1| - c) ^ 2 ∂μ_c =
            (∫ φ, (ρ φ - 1) ^ 2 ∂μ_c) - 2 * c * c + c ^ 2 := by
          have hexp : (fun φ => (|ρ φ - 1| - c) ^ 2) =
              fun φ => ((ρ φ - 1) ^ 2 - 2 * c * |ρ φ - 1|) + c ^ 2 := by
            funext φ; rw [sub_sq, sq_abs]; ring
          rw [hexp, integral_add hdiff_int (integrable_const (c ^ 2)),
            integral_sub hsub_int h2c_int, integral_const_mul,
            integral_const, probReal_univ, one_smul]
        rw [hcalc] at hsq_nn
        exact Real.le_sqrt_of_sq_le (by linarith)
      rw [Real.norm_eq_abs, hRN, ← integral_sub hYρ_int hY_int]
      have hfact : (fun φ => Y φ * ρ φ - Y φ) = fun φ => Y φ * (ρ φ - 1) := by funext φ; ring
      have hYdiff_int : Integrable (fun φ => Y φ * (ρ φ - 1)) μ_c :=
        (hYρ_int.sub hY_int).congr (Eventually.of_forall fun φ => by simp only [Pi.sub_apply]; ring)
      rw [hfact]
      calc |∫ φ, Y φ * (ρ φ - 1) ∂μ_c|
          ≤ ∫ φ, |Y φ * (ρ φ - 1)| ∂μ_c := abs_integral_le_integral_abs
        _ ≤ ∫ φ, ‖Φ‖ * |ρ φ - 1| ∂μ_c := by
            refine integral_mono hYdiff_int.abs
              ((hρ_int.sub (integrable_const 1)).abs.const_mul ‖Φ‖) fun φ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using Φ.norm_coe_le_norm _) (abs_nonneg _)
        _ = ‖Φ‖ * ∫ φ, |ρ φ - 1| ∂μ_c := integral_const_mul _ _
        _ ≤ ‖Φ‖ * Real.sqrt (∫ φ, (ρ φ - 1) ^ 2 ∂μ_c) :=
            mul_le_mul_of_nonneg_left hcs (norm_nonneg Φ)
    · have hsqrt : Tendsto (fun n => Real.sqrt (
        let μ := latticeGibbsMeasure n hL S.lam (1 + S.mu_c + S.B_a n)
        let Z_d := (latticePartition n hL S.lam (S.b_c n)).toReal
        let Z_c := (latticePartition n hL S.lam (1 + S.mu_c + S.B_a n)).toReal
        let ρ (φ : LatSite n hL → ℝ) :=
          (Z_c / Z_d) * Real.exp
            (-((S.d_a n - S.mu_c) / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2)
        ∫ φ, (ρ φ - 1) ^ 2 ∂μ)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hl2
      simpa using hsqrt.const_mul ‖Φ‖
  have hsum := hdiff_zero.add hmesh
  simpa only [zero_add, sub_add_cancel] using hsum

/-- Elementary finite-sum Cauchy-Schwarz: `(∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2`. -/
private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    have hcs : 2 * f a * (∑ i ∈ s, f i) ≤ (s.card : ℝ) * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2 := by
      have h1 : ∑ i ∈ s, (f a - f i) ^ 2 ≥ 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : ∑ i ∈ s, (f a - f i) ^ 2 =
          (s.card : ℝ) * (f a) ^ 2 - 2 * f a * (∑ i ∈ s, f i) + ∑ i ∈ s, (f i) ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
      linarith
    have hsq : (f a + ∑ i ∈ s, f i) ^ 2 = (f a) ^ 2 + 2 * f a * (∑ i ∈ s, f i) + (∑ i ∈ s, f i) ^ 2 := by
      ring
    nlinarith

private lemma integrable_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (Eventually.of_forall fun x => by simp [Finset.sum_insert ha])

private lemma integral_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_sum' fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Elementary product-square bound: `(∏ i : Fin m, a i)^2 ≤ 1 + ∑ i : Fin m, (a i)^(2*m)`. -/
private lemma prod_sq_le_one_add_sum_pow {m : ℕ} (a : Fin m → ℝ) :
    (∏ i : Fin m, a i) ^ 2 ≤ 1 + ∑ i : Fin m, (a i) ^ (2 * m) := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |a i|) hne
    have hprod : |∏ i : Fin m, a i| ≤ |a i₀| ^ m := by
      rw [Finset.abs_prod]
      have hprod_s : ∀ s : Finset (Fin m), ∏ i ∈ s, |a i| ≤ ∏ _i ∈ s, |a i₀| := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          rw [Finset.prod_insert hx, Finset.prod_insert hx]
          exact mul_le_mul (hi₀ x (Finset.mem_univ x)) ih
            (Finset.prod_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
      exact (hprod_s Finset.univ).trans_eq (by simp)
    have hsq : (∏ i : Fin m, a i) ^ 2 ≤ (a i₀) ^ (2 * m) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hprod 2
      rw [sq_abs, ← pow_mul, mul_comm m 2, pow_mul, sq_abs, ← pow_mul] at h1
      exact h1
    have hsingle : (a i₀) ^ (2 * m) ≤ ∑ i : Fin m, (a i) ^ (2 * m) :=
      Finset.single_le_sum (f := fun i => (a i) ^ (2 * m))
        (fun i _ => by rw [pow_mul]; positivity) (Finset.mem_univ i₀)
    linarith

/-- Evaluation of a `FieldPoly` on a lattice configuration `φ`. -/
private def evalLatPoly (n halfL : ℕ) (P : FieldPoly) (φ : LatSite n halfL → ℝ) : ℝ :=
  ∑ k : Fin P.terms, P.coeff k * ∏ j : Fin (P.deg k), latticeSmear n halfL (P.tests k j) φ

private lemma evalLatPoly_continuous (n halfL : ℕ) (P : FieldPoly) :
    Continuous (evalLatPoly n halfL P) := by
  unfold evalLatPoly latticeSmear; fun_prop

private lemma fieldPoly_eval_continuous (P : FieldPoly) : Continuous P.eval := by
  unfold FieldPoly.eval
  have heval : ∀ f : RealTest, Continuous (fun ξ : TemperedField => ξ f) := fun f =>
    continuous_eval_const f
  fun_prop

private lemma evalLatPoly_integrable_sq (n halfL : ℕ) (lam b : ℝ) (hlam : 0 < lam)
    (P : FieldPoly) :
    Integrable (fun φ => (evalLatPoly n halfL P φ) ^ 2) (latticeGibbsMeasure n halfL lam b) := by
  haveI : IsProbabilityMeasure (latticeGibbsMeasure n halfL lam b) :=
    LatticeBasics.latticeGibbsMeasure_isProbabilityMeasure n halfL lam b hlam
  let μ := latticeGibbsMeasure n halfL lam b
  have hterm_sq : ∀ k : Fin P.terms,
      Integrable (fun φ => (P.coeff k * ∏ j : Fin (P.deg k), latticeSmear n halfL (P.tests k j) φ) ^ 2) μ := by
    intro k
    have hdom : Integrable (fun φ => (P.coeff k) ^ 2 *
        (1 + ∑ j : Fin (P.deg k), (latticeSmear n halfL (P.tests k j) φ) ^ (2 * P.deg k))) μ := by
      refine ((integrable_const (1 : ℝ)).add ?_).const_mul _
      refine integrable_sum' fun j _ => ?_
      have hp := LatticeBasics.latticeGibbsMeasure_integrable_smear_prod n halfL lam b hlam
        (m := 2 * P.deg k) (fun _ => fun u => P.tests k j (sitePos n halfL u))
      refine hp.congr (Eventually.of_forall fun φ => ?_)
      simp [latticeSmear, Finset.prod_const]
    refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold latticeSmear; fun_prop))
      (Eventually.of_forall fun φ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    exact mul_le_mul_of_nonneg_left (prod_sq_le_one_add_sum_pow _) (sq_nonneg _)
  have hdom : Integrable (fun φ => (P.terms : ℝ) *
      ∑ k : Fin P.terms, (P.coeff k * ∏ j : Fin (P.deg k), latticeSmear n halfL (P.tests k j) φ) ^ 2) μ :=
    (integrable_sum' fun k _ => hterm_sq k).const_mul _
  refine hdom.mono' ((evalLatPoly_continuous n halfL P).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun φ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa [evalLatPoly] using
    sq_sum_le_card_mul_sum_sq' (Finset.univ)
      (fun k : Fin P.terms => P.coeff k * ∏ j : Fin (P.deg k), latticeSmear n halfL (P.tests k j) φ)

/-- Uniform `L²` bound on `evalLatPoly n halfL P` across all large `(n, halfL)`. -/
private lemma evalLatPoly_L2_uniform_bound (S : Phi4Data) (hZ : ZhaoInputs S) (hH : HuangInputs S)
    (P : FieldPoly) {R : ℝ} (hR : 1 ≤ R)
    (hsupp : ∀ k j, tsupport (P.tests k j : E3 → ℝ) ⊆ cube R) :
    ∃ C_P : ℝ, 0 ≤ C_P ∧
      ∀ (n halfL : ℕ), 1 ≤ n →
        2 * R + 1 ≤ (evenSide halfL : ℝ) / 10 →
        (∀ u : LatSite n halfL, 0 ≤ S.S_lat n halfL u) →
        (∀ x : E3, supNorm x ≤ (evenSide halfL : ℝ) / 10 →
          |S.S_cell n halfL x - S.G_a_cell n x| ≤ hZ.C_Z * S.A_a n (evenSide halfL : ℝ)) →
        ∫ φ, (evalLatPoly n halfL P φ) ^ 2 ∂(latticeGibbsMeasure n halfL S.lam (S.b_c n)) ≤ C_P := by
  let K_R : ℝ := (2 * (R + 1)) ^ 3 *
    ((hZ.C_Z / hZ.c_Z) * (2 * R + 1) ^ 2 + (2 * (2 * R + 1)) ^ 3 * (hZ.C_Z ^ 2 / hZ.c_Z))
  have hcZ := hZ.hc_Z; have hCZ := hZ.hC_Z
  have hKR : 0 ≤ K_R := by dsimp [K_R]; positivity
  let C_P : ℝ := (P.terms : ℝ) * ∑ k : Fin P.terms, (P.coeff k) ^ 2 *
    (1 + ∑ j : Fin (P.deg k),
      (2 : ℝ) ^ (2 * P.deg k + 1) * (Nat.doubleFactorial (2 * P.deg k - 1) : ℝ) *
        ((SchwartzMap.seminorm ℝ 0 0 (P.tests k j)) ^ 2 * K_R) ^ P.deg k)
  refine ⟨C_P, ?_, fun n halfL hn hRL hSnn hdiff => ?_⟩
  · dsimp [C_P]
    refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) ?_)
    refine add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => ?_)
    have : 0 ≤ SchwartzMap.seminorm ℝ 0 0 (P.tests k j) := apply_nonneg _ _
    positivity
  · set μ := latticeGibbsMeasure n halfL S.lam (S.b_c n)
    haveI : IsProbabilityMeasure μ :=
      LatticeBasics.latticeGibbsMeasure_isProbabilityMeasure n halfL S.lam (S.b_c n) S.hlam
    have hpt : ∀ φ : LatSite n halfL → ℝ, (evalLatPoly n halfL P φ) ^ 2 ≤
        (P.terms : ℝ) * ∑ k : Fin P.terms, (P.coeff k) ^ 2 *
          (1 + ∑ j : Fin (P.deg k), (latticeSmear n halfL (P.tests k j) φ) ^ (2 * P.deg k)) := fun φ => by
      have h1 := sq_sum_le_card_mul_sum_sq' Finset.univ
        (fun k : Fin P.terms => P.coeff k * ∏ j : Fin (P.deg k), latticeSmear n halfL (P.tests k j) φ)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _))
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (prod_sq_le_one_add_sum_pow _) (sq_nonneg _)
    have hint_pow : ∀ (k : Fin P.terms) (j : Fin (P.deg k)),
        Integrable (fun φ => (latticeSmear n halfL (P.tests k j) φ) ^ (2 * P.deg k)) μ := fun k j => by
      have hp := LatticeBasics.latticeGibbsMeasure_integrable_smear_prod n halfL S.lam (S.b_c n)
        S.hlam (m := 2 * P.deg k) (fun _ => fun u => P.tests k j (sitePos n halfL u))
      refine hp.congr (Eventually.of_forall fun φ => ?_)
      simp [latticeSmear, Finset.prod_const]
    have hint_k : ∀ k : Fin P.terms, Integrable (fun φ => (P.coeff k) ^ 2 *
        (1 + ∑ j : Fin (P.deg k), (latticeSmear n halfL (P.tests k j) φ) ^ (2 * P.deg k))) μ := fun k =>
      ((integrable_const (1 : ℝ)).add (integrable_sum' fun j _ => hint_pow k j)).const_mul _
    have hint_rhs : Integrable (fun φ => (P.terms : ℝ) * ∑ k : Fin P.terms, (P.coeff k) ^ 2 *
        (1 + ∑ j : Fin (P.deg k), (latticeSmear n halfL (P.tests k j) φ) ^ (2 * P.deg k))) μ :=
      (integrable_sum' fun k _ => hint_k k).const_mul _
    calc ∫ φ, (evalLatPoly n halfL P φ) ^ 2 ∂μ
        ≤ ∫ φ, (P.terms : ℝ) * ∑ k : Fin P.terms, (P.coeff k) ^ 2 *
            (1 + ∑ j : Fin (P.deg k), (latticeSmear n halfL (P.tests k j) φ) ^ (2 * P.deg k)) ∂μ :=
          integral_mono (evalLatPoly_integrable_sq n halfL S.lam (S.b_c n) S.hlam P) hint_rhs hpt
      _ = (P.terms : ℝ) * ∑ k : Fin P.terms, (P.coeff k) ^ 2 *
            (1 + ∑ j : Fin (P.deg k),
              ∫ φ, (latticeSmear n halfL (P.tests k j) φ) ^ (2 * P.deg k) ∂μ) := by
          rw [integral_const_mul, integral_sum' fun k _ => hint_k k]
          congr 1; refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_const_mul, integral_add (integrable_const 1)
            (integrable_sum' fun j _ => hint_pow k j),
            integral_const, probReal_univ, one_smul, integral_sum' fun j _ => hint_pow k j]
      _ ≤ C_P := by
          dsimp only [C_P]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_))
              (sq_nonneg _)) (Nat.cast_nonneg _)
          exact lattice_smear_L2p_bound_signed hZ hH hn hR (apply_nonneg _ _) hRL hSnn hdiff
            (P.deg k) (fun u => P.tests k j (sitePos n halfL u))
            (fun u => realTest_abs_le (P.tests k j) _)
            (fun u hu => hsupp k j (subset_tsupport _ hu))

/-- Stage A: Polynomial moment convergence from `μ_d(n, k)` → `S.torusLaw k S.mu_c` → `S.criticalLaw`. -/
private lemma poly_moment_transfer (S : Phi4Setup)
    (hZ : ZhaoInputs S) (hH : HuangInputs S) (hG : Goel287Inputs S)
    (P : FieldPoly) {R : ℝ} (hR : 1 ≤ R)
    (hsupp : ∀ k j, HasCompactSupport (P.tests k j : E3 → ℝ) ∧
      tsupport (P.tests k j : E3 → ℝ) ⊆ cube R) :
    ∃ (k₀ : ℕ) (C_P : ℝ), 0 ≤ C_P ∧
      (∀ k, k₀ ≤ k →
        Integrable P.eval (S.torusLaw k S.mu_c).toMeasure ∧
        ∫ ξ, (P.eval ξ) ^ 2 ∂(S.torusLaw k S.mu_c).toMeasure ≤ C_P ∧
        Tendsto (fun n => ∫ φ, evalLatPoly n (dyadicHalf k) P φ
            ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (S.b_c n)))
          atTop (𝓝 (∫ ξ, P.eval ξ ∂(S.torusLaw k S.mu_c).toMeasure))) ∧
      Integrable P.eval S.criticalLaw.toMeasure ∧
      Integrable (fun ξ => (P.eval ξ) ^ 2) S.criticalLaw.toMeasure ∧
      ∫ ξ, (P.eval ξ) ^ 2 ∂S.criticalLaw.toMeasure ≤ C_P ∧
      Tendsto (fun k => ∫ ξ, P.eval ξ ∂(S.torusLaw k S.mu_c).toMeasure)
        atTop (𝓝 (∫ ξ, P.eval ξ ∂S.criticalLaw.toMeasure)) := by
  obtain ⟨halfL₀, htorus⟩ := hZ.torus_comp
  obtain ⟨C_P, hCP_nn, hL2_unif⟩ :=
    evalLatPoly_L2_uniform_bound S hZ hH P hR (fun k j => (hsupp k j).2)
  -- Pick k₀ large enough for k_min, halfL₀, and 2R + 1 ≤ L_k / 10
  obtain ⟨k_R, hk_R⟩ : ∃ k_R : ℕ, 20 * R + 10 ≤ (2 : ℝ) ^ (k_R + 1) := by
    obtain ⟨m, hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
      |>.eventually_ge_atTop (20 * R + 10)).exists
    exact ⟨m, hm.trans (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) m])⟩
  let k₀ : ℕ := max hG.k_min (max (halfL₀ + 1) k_R)
  -- Pack all test functions in P into Fin d
  let e := Fintype.equivFin (Σ t : Fin P.terms, Fin (P.deg t))
  let d : ℕ := Fintype.card (Σ t : Fin P.terms, Fin (P.deg t))
  let f : Fin d → RealTest := fun idx => P.tests (e.symm idx).1 (e.symm idx).2
  let polyMap : (Fin d → ℝ) → ℝ := fun v =>
    ∑ t : Fin P.terms, P.coeff t * ∏ j : Fin (P.deg t), v (e ⟨t, j⟩)
  have hpolyMap_cont : Continuous polyMap := by dsimp [polyMap]; fun_prop
  have hcompose_lat : ∀ (n halfL : ℕ) (φ : LatSite n halfL → ℝ),
      evalLatPoly n halfL P φ = polyMap (fun idx => latticeSmear n halfL (f idx) φ) := fun n halfL φ => by
    dsimp only [evalLatPoly, polyMap, f]
    refine Finset.sum_congr rfl fun t _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rw [Equiv.symm_apply_apply]
  have hcompose_cont : ∀ ξ : TemperedField,
      P.eval ξ = polyMap (fun idx => ξ (f idx)) := fun ξ => by
    dsimp only [FieldPoly.eval, polyMap, f]
    refine Finset.sum_congr rfl fun t _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rw [Equiv.symm_apply_apply]
  have hwrap : ∀ Ψ : BoundedContinuousFunction ℝ ℝ,
      ∃ Φ : BoundedContinuousFunction (Fin d → ℝ) ℝ, ∀ v, Φ v = Ψ (polyMap v) := fun Ψ =>
    ⟨BoundedContinuousFunction.mkOfBound ⟨fun v => Ψ (polyMap v), Ψ.continuous.comp hpolyMap_cont⟩
      (2 * ‖Ψ‖) (fun v w => by
        dsimp only [ContinuousMap.coe_mk]
        rw [Real.dist_eq]
        have h1 := Ψ.norm_coe_le_norm (polyMap v)
        have h2 := Ψ.norm_coe_le_norm (polyMap w)
        rw [Real.norm_eq_abs] at h1 h2
        have htri := abs_sub_le (Ψ (polyMap v)) 0 (Ψ (polyMap w))
        rw [sub_zero, zero_sub, abs_neg] at htri
        linarith), fun _ => rfl⟩
  -- Step 1: For each k ≥ k₀, pass n → ∞ via pushforward to ℝ and tendsto_integral_of_uniform_L2
  have htorus_k : ∀ k, k₀ ≤ k →
      Integrable P.eval (S.torusLaw k S.mu_c).toMeasure ∧
      Integrable (fun ξ => (P.eval ξ) ^ 2) (S.torusLaw k S.mu_c).toMeasure ∧
      ∫ ξ, (P.eval ξ) ^ 2 ∂(S.torusLaw k S.mu_c).toMeasure ≤ C_P ∧
      Tendsto (fun n => ∫ φ, evalLatPoly n (dyadicHalf k) P φ
          ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (S.b_c n)))
        atTop (𝓝 (∫ ξ, P.eval ξ ∂(S.torusLaw k S.mu_c).toMeasure)) := by
    intro k hk
    have hk_min : hG.k_min ≤ k := le_trans (le_max_left _ _) hk
    have hk_hL : halfL₀ ≤ dyadicHalf k := by
      have h1 : halfL₀ + 1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
      have h2 : k < 2 ^ k := Nat.lt_two_pow_self
      unfold dyadicHalf; omega
    have hRL : 2 * R + 1 ≤ (evenSide (dyadicHalf k) : ℝ) / 10 := by
      have hkR : k_R ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
      rw [evenSide_dyadicHalf_real]
      have hpow : (2 : ℝ) ^ (k_R + 1) ≤ (2 : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    obtain ⟨n₀, hn₀⟩ := htorus (dyadicHalf k) hk_hL
    let n_start : ℕ := max 1 n₀
    let ν_n (m : ℕ) : Measure ℝ :=
      (latticeGibbsMeasure (m + n_start) (dyadicHalf k) S.lam (S.b_c (m + n_start))).map
        (evalLatPoly (m + n_start) (dyadicHalf k) P)
    let ν : Measure ℝ := (S.torusLaw k S.mu_c).toMeasure.map P.eval
    haveI : ∀ m, IsProbabilityMeasure (ν_n m) := fun m => by
      haveI := LatticeBasics.latticeGibbsMeasure_isProbabilityMeasure (m + n_start) (dyadicHalf k)
        S.lam (S.b_c (m + n_start)) S.hlam
      exact ⟨by
        rw [Measure.map_apply (evalLatPoly_continuous _ _ P).measurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
    haveI : IsProbabilityMeasure ν :=
      ⟨by
        rw [Measure.map_apply (fieldPoly_eval_continuous P).measurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
    have hf_supp_k : ∀ idx : Fin d, HasCompactSupport (f idx : E3 → ℝ) ∧
        tsupport (f idx : E3 → ℝ) ⊆ cube ((evenSide (dyadicHalf k) : ℝ) / 4) := fun idx =>
      ⟨(hsupp _ _).1, (hsupp _ _).2.trans fun x hx =>
        le_trans (show supNorm x ≤ R from hx) (by linarith [hR, hRL])⟩
    have hL2_int : ∀ m, Integrable (fun t : ℝ => t ^ 2) (ν_n m) := fun m => by
      rw [integrable_map_measure (continuous_pow 2).aestronglyMeasurable
        (evalLatPoly_continuous _ _ P).measurable.aemeasurable]
      exact evalLatPoly_integrable_sq _ _ S.lam _ S.hlam P
    have hL2_bdd : ∀ m, ∫ t : ℝ, t ^ 2 ∂(ν_n m) ≤ C_P := fun m => by
      rw [integral_map (evalLatPoly_continuous _ _ P).measurable.aemeasurable
        (continuous_pow 2).aestronglyMeasurable]
      have hn1 : 1 ≤ m + n_start := le_trans (le_max_left 1 n₀) (Nat.le_add_left _ _)
      have hnn0 : n₀ ≤ m + n_start := le_trans (le_max_right 1 n₀) (Nat.le_add_left _ _)
      exact hL2_unif (m + n_start) (dyadicHalf k) hn1 hRL (hn₀ _ hnn0).1 (hn₀ _ hnn0).2.1
    have hweak : ∀ Ψ : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun m => ∫ t : ℝ, Ψ t ∂(ν_n m)) atTop (𝓝 (∫ t : ℝ, Ψ t ∂ν)) := by
      intro Ψ
      obtain ⟨Φ, hΦ⟩ := hwrap Ψ
      have htransfer := (gibbs_density_transfer S hG k hk_min d f hf_supp_k Φ).comp
        (tendsto_add_atTop_nat n_start)
      have hlhs : (fun m => ∫ t : ℝ, Ψ t ∂(ν_n m)) = fun m =>
          ∫ φ, Φ (fun i => latticeSmear (m + n_start) (dyadicHalf k) (f i) φ)
            ∂(latticeGibbsMeasure (m + n_start) (dyadicHalf k) S.lam (S.b_c (m + n_start))) := by
        funext m
        rw [integral_map (evalLatPoly_continuous _ _ P).measurable.aemeasurable
          Ψ.continuous.aestronglyMeasurable]
        congr 1; funext φ; rw [hcompose_lat, hΦ]
      have hrhs : ∫ t : ℝ, Ψ t ∂ν = ∫ ξ, Φ (fun i => ξ (f i)) ∂(S.torusLaw k S.mu_c).toMeasure := by
        rw [integral_map (fieldPoly_eval_continuous P).measurable.aemeasurable
          Ψ.continuous.aestronglyMeasurable]
        congr 1; funext ξ; rw [hcompose_cont, hΦ]
      rw [hlhs, hrhs]
      exact htransfer
    obtain ⟨hInt_ν, hInt2_ν, hL2_ν, htend_ν⟩ :=
      Analysis3D.tendsto_integral_of_uniform_L2 (μ_n := ν_n) (μ := ν)
        (X_n := fun _ => id) (X := id) hCP_nn (fun _ => measurable_id) measurable_id
        hL2_int hL2_bdd hweak
    have hInt_P : Integrable P.eval (S.torusLaw k S.mu_c).toMeasure := by
      rwa [integrable_map_measure continuous_id.aestronglyMeasurable
        (fieldPoly_eval_continuous P).measurable.aemeasurable] at hInt_ν
    have hInt2_P : Integrable (fun ξ => (P.eval ξ) ^ 2) (S.torusLaw k S.mu_c).toMeasure := by
      dsimp only [id_eq] at hInt2_ν
      rwa [integrable_map_measure (continuous_pow 2).aestronglyMeasurable
        (fieldPoly_eval_continuous P).measurable.aemeasurable] at hInt2_ν
    have hL2_P : ∫ ξ, (P.eval ξ) ^ 2 ∂(S.torusLaw k S.mu_c).toMeasure ≤ C_P := by
      dsimp only [id_eq] at hL2_ν
      rwa [integral_map (fieldPoly_eval_continuous P).measurable.aemeasurable
        (continuous_pow 2).aestronglyMeasurable] at hL2_ν
    have htend_shift : Tendsto (fun m => ∫ φ, evalLatPoly (m + n_start) (dyadicHalf k) P φ
        ∂(latticeGibbsMeasure (m + n_start) (dyadicHalf k) S.lam (S.b_c (m + n_start))))
        atTop (𝓝 (∫ ξ, P.eval ξ ∂(S.torusLaw k S.mu_c).toMeasure)) := by
      have h1 : (fun m => ∫ t : ℝ, t ∂(ν_n m)) = fun m =>
          ∫ φ, evalLatPoly (m + n_start) (dyadicHalf k) P φ
            ∂(latticeGibbsMeasure (m + n_start) (dyadicHalf k) S.lam (S.b_c (m + n_start))) := by
        funext m
        exact integral_map (evalLatPoly_continuous _ _ P).measurable.aemeasurable
          continuous_id.aestronglyMeasurable
      have h2 : ∫ t : ℝ, t ∂ν = ∫ ξ, P.eval ξ ∂(S.torusLaw k S.mu_c).toMeasure :=
        integral_map (fieldPoly_eval_continuous P).measurable.aemeasurable
          continuous_id.aestronglyMeasurable
      simpa only [id_eq, h1, h2] using htend_ν
    exact ⟨hInt_P, hInt2_P, hL2_P, (tendsto_add_atTop_iff_nat n_start).mp htend_shift⟩
  -- Step 2: Pass k → ∞ to S.criticalLaw
  let σ_k (m : ℕ) : Measure ℝ := (S.torusLaw (m + k₀) S.mu_c).toMeasure.map P.eval
  let σ : Measure ℝ := S.criticalLaw.toMeasure.map P.eval
  haveI : ∀ m, IsProbabilityMeasure (σ_k m) := fun m =>
    ⟨by
      rw [Measure.map_apply (fieldPoly_eval_continuous P).measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
  haveI : IsProbabilityMeasure σ :=
    ⟨by
      rw [Measure.map_apply (fieldPoly_eval_continuous P).measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
  have hL2_int_k : ∀ m, Integrable (fun t : ℝ => t ^ 2) (σ_k m) := fun m => by
    rw [integrable_map_measure (continuous_pow 2).aestronglyMeasurable
      (fieldPoly_eval_continuous P).measurable.aemeasurable]
    exact (htorus_k (m + k₀) (Nat.le_add_left _ _)).2.1
  have hL2_bdd_k : ∀ m, ∫ t : ℝ, t ^ 2 ∂(σ_k m) ≤ C_P := fun m => by
    rw [integral_map (fieldPoly_eval_continuous P).measurable.aemeasurable
      (continuous_pow 2).aestronglyMeasurable]
    exact (htorus_k (m + k₀) (Nat.le_add_left _ _)).2.2.1
  have hweak_k : ∀ Ψ : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun m => ∫ t : ℝ, Ψ t ∂(σ_k m)) atTop (𝓝 (∫ t : ℝ, Ψ t ∂σ)) := by
    intro Ψ
    obtain ⟨Φ, hΦ⟩ := hwrap Ψ
    have hvol := (S.volume_limit_critical d f (fun idx => (hsupp _ _).1) Φ).comp
      (tendsto_add_atTop_nat k₀)
    have hlhs : (fun m => ∫ t : ℝ, Ψ t ∂(σ_k m)) = fun m =>
        ∫ ξ, Φ (fun i => ξ (f i)) ∂(S.torusLaw (m + k₀) S.mu_c).toMeasure := by
      funext m
      rw [integral_map (fieldPoly_eval_continuous P).measurable.aemeasurable
        Ψ.continuous.aestronglyMeasurable]
      congr 1; funext ξ; rw [hcompose_cont, hΦ]
    have hrhs : ∫ t : ℝ, Ψ t ∂σ = ∫ ξ, Φ (fun i => ξ (f i)) ∂S.criticalLaw.toMeasure := by
      rw [integral_map (fieldPoly_eval_continuous P).measurable.aemeasurable
        Ψ.continuous.aestronglyMeasurable]
      congr 1; funext ξ; rw [hcompose_cont, hΦ]
    rw [hlhs, hrhs]
    exact hvol
  obtain ⟨hInt_σ, hInt2_σ, hL2_σ, htend_σ⟩ :=
    Analysis3D.tendsto_integral_of_uniform_L2 (μ_n := σ_k) (μ := σ)
      (X_n := fun _ => id) (X := id) hCP_nn (fun _ => measurable_id) measurable_id
      hL2_int_k hL2_bdd_k hweak_k
  have hInt_crit : Integrable P.eval S.criticalLaw.toMeasure := by
    rwa [integrable_map_measure continuous_id.aestronglyMeasurable
      (fieldPoly_eval_continuous P).measurable.aemeasurable] at hInt_σ
  have hInt2_crit : Integrable (fun ξ => (P.eval ξ) ^ 2) S.criticalLaw.toMeasure := by
    dsimp only [id_eq] at hInt2_σ
    rwa [integrable_map_measure (continuous_pow 2).aestronglyMeasurable
      (fieldPoly_eval_continuous P).measurable.aemeasurable] at hInt2_σ
  have hL2_crit : ∫ ξ, (P.eval ξ) ^ 2 ∂S.criticalLaw.toMeasure ≤ C_P := by
    dsimp only [id_eq] at hL2_σ
    rwa [integral_map (fieldPoly_eval_continuous P).measurable.aemeasurable
      (continuous_pow 2).aestronglyMeasurable] at hL2_σ
  have htend_k : Tendsto (fun k => ∫ ξ, P.eval ξ ∂(S.torusLaw k S.mu_c).toMeasure)
      atTop (𝓝 (∫ ξ, P.eval ξ ∂S.criticalLaw.toMeasure)) := by
    have hshift : Tendsto (fun m => ∫ ξ, P.eval ξ ∂(S.torusLaw (m + k₀) S.mu_c).toMeasure)
        atTop (𝓝 (∫ ξ, P.eval ξ ∂S.criticalLaw.toMeasure)) := by
      have h1 : (fun m => ∫ t : ℝ, t ∂(σ_k m)) = fun m =>
          ∫ ξ, P.eval ξ ∂(S.torusLaw (m + k₀) S.mu_c).toMeasure := by
        funext m
        exact integral_map (fieldPoly_eval_continuous P).measurable.aemeasurable
          continuous_id.aestronglyMeasurable
      have h2 : ∫ t : ℝ, t ∂σ = ∫ ξ, P.eval ξ ∂S.criticalLaw.toMeasure :=
        integral_map (fieldPoly_eval_continuous P).measurable.aemeasurable
          continuous_id.aestronglyMeasurable
      simpa only [id_eq, h1, h2] using htend_σ
    exact (tendsto_add_atTop_iff_nat k₀).mp hshift
  exact ⟨k₀, C_P, hCP_nn, fun k hk =>
    let ⟨h1, _, h3, h4⟩ := htorus_k k hk
    ⟨h1, h3, h4⟩,
    hInt_crit, hInt2_crit, hL2_crit, htend_k⟩

/-! ### Block 3: Countable uniformly dense smooth family, diagonal `(k_seq, n_seq)`, and weak `L²` limit `G` -/

private inductive RatPoly3 : Type
  | const : ℚ → RatPoly3
  | coord : Fin 3 → RatPoly3
  | add : RatPoly3 → RatPoly3 → RatPoly3
  | mul : RatPoly3 → RatPoly3 → RatPoly3

private def ratEncode : ℚ → ℕ := Classical.choose (Countable.exists_injective_nat ℚ)

private lemma ratEncode_injective : Function.Injective ratEncode :=
  Classical.choose_spec (Countable.exists_injective_nat ℚ)

private def RatPoly3.encode : RatPoly3 → ℕ
  | .const q => 4 * ratEncode q
  | .coord i => 4 * i.val + 1
  | .add p₁ p₂ => 4 * Nat.pair p₁.encode p₂.encode + 2
  | .mul p₁ p₂ => 4 * Nat.pair p₁.encode p₂.encode + 3

private lemma RatPoly3.encode_injective : Function.Injective RatPoly3.encode := by
  intro p₁
  induction p₁ with
  | const q₁ =>
    intro p₂ h; cases p₂ with
    | const q₂ =>
      simp only [RatPoly3.encode] at h
      exact congrArg RatPoly3.const (ratEncode_injective (by omega))
    | coord _ => simp only [RatPoly3.encode] at h; omega
    | add _ _ => simp only [RatPoly3.encode] at h; omega
    | mul _ _ => simp only [RatPoly3.encode] at h; omega
  | coord i₁ =>
    intro p₂ h; cases p₂ with
    | const _ => simp only [RatPoly3.encode] at h; omega
    | coord i₂ =>
      simp only [RatPoly3.encode] at h
      exact congrArg RatPoly3.coord (Fin.ext (by omega))
    | add _ _ => simp only [RatPoly3.encode] at h; omega
    | mul _ _ => simp only [RatPoly3.encode] at h; omega
  | add a₁ b₁ iha ihb =>
    intro p₂ h; cases p₂ with
    | const _ => simp only [RatPoly3.encode] at h; omega
    | coord _ => simp only [RatPoly3.encode] at h; omega
    | add a₂ b₂ =>
      simp only [RatPoly3.encode] at h
      have hp : Nat.pair a₁.encode b₁.encode = Nat.pair a₂.encode b₂.encode := by omega
      have h1 := congrArg (fun n => (Nat.unpair n).1) hp
      have h2 := congrArg (fun n => (Nat.unpair n).2) hp
      simp only [Nat.unpair_pair] at h1 h2
      rw [iha h1, ihb h2]
    | mul _ _ => simp only [RatPoly3.encode] at h; omega
  | mul a₁ b₁ iha ihb =>
    intro p₂ h; cases p₂ with
    | const _ => simp only [RatPoly3.encode] at h; omega
    | coord _ => simp only [RatPoly3.encode] at h; omega
    | add _ _ => simp only [RatPoly3.encode] at h; omega
    | mul a₂ b₂ =>
      simp only [RatPoly3.encode] at h
      have hp : Nat.pair a₁.encode b₁.encode = Nat.pair a₂.encode b₂.encode := by omega
      have h1 := congrArg (fun n => (Nat.unpair n).1) hp
      have h2 := congrArg (fun n => (Nat.unpair n).2) hp
      simp only [Nat.unpair_pair] at h1 h2
      rw [iha h1, ihb h2]

private instance : Countable RatPoly3 := RatPoly3.encode_injective.countable

private def RatPoly3.eval : RatPoly3 → E3 → ℝ
  | .const q, _ => (q : ℝ)
  | .coord i, x => x i
  | .add p₁ p₂, x => p₁.eval x + p₂.eval x
  | .mul p₁ p₂, x => p₁.eval x * p₂.eval x

private lemma RatPoly3.contDiff (p : RatPoly3) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p.eval := by
  induction p with
  | const q => exact contDiff_const
  | coord i =>
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  | add p₁ p₂ ih₁ ih₂ => exact ih₁.add ih₂
  | mul p₁ p₂ ih₁ ih₂ => exact ih₁.mul ih₂

private def cubeBump (M : ℕ) : ContDiffBump (0 : E3) where
  rIn := Real.sqrt 3 * ((M : ℝ) + 1)
  rOut := Real.sqrt 3 * ((M : ℝ) + 1) + 1
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

private def denseTest (M : ℕ) (p : RatPoly3) : RealTest :=
  Witness.ofSmoothCompact (p.contDiff.mul ((cubeBump M).contDiff (n := (⊤ : ℕ∞))))
    ((cubeBump M).hasCompactSupport.mul_left)

private lemma denseTest_apply (M : ℕ) (p : RatPoly3) (x : E3) :
    denseTest M p x = p.eval x * (cubeBump M : E3 → ℝ) x :=
  rfl

private lemma denseTest_hasCompactSupport (M : ℕ) (p : RatPoly3) :
    HasCompactSupport (denseTest M p : E3 → ℝ) :=
  (cubeBump M).hasCompactSupport.mul_left

private lemma denseTest_tsupport_subset (M : ℕ) (p : RatPoly3) :
    tsupport (denseTest M p : E3 → ℝ) ⊆ cube (2 * (M : ℝ) + 3) := by
  refine (tsupport_mul_subset_right (f := p.eval) (g := (cubeBump M : E3 → ℝ))).trans ?_
  have hcb : tsupport (cubeBump M : E3 → ℝ) ⊆
      Metric.closedBall (0 : E3) (Real.sqrt 3 * ((M : ℝ) + 1) + 1) := by
    rw [(cubeBump M).tsupport_eq]
    rfl
  refine hcb.trans fun x hx => ?_
  have h1 : supNorm x ≤ Real.sqrt 3 * ((M : ℝ) + 1) + 1 :=
    Analysis3D.closedBall_subset_cube _ hx
  have hsq3 : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hM : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
  change supNorm x ≤ 2 * (M : ℝ) + 3
  nlinarith

/-- Uniform density of `denseTest M p` (`p : RatPoly3`) in `{f : RealTest | tsupport f ⊆ cube M}`. -/
private lemma denseTest_approx (M : ℕ) (f : RealTest)
    (hf : tsupport (f : E3 → ℝ) ⊆ cube (M : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : RatPoly3, ∀ x : E3, |denseTest M p x - f x| < ε := by
  let K : Set E3 := cube (2 * (M : ℝ) + 3)
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp (Analysis3D.cube_isCompact _)
  let coordMap (i : Fin 3) : C(K, ℝ) :=
    ⟨fun x => x.1 i, (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_subtype_val⟩
  let A : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ (Set.range coordMap)
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hex : ∃ i : Fin 3, x.1 i ≠ y.1 i := by
      by_contra hall
      push Not at hall
      exact hne (by ext i; exact hall i)
    obtain ⟨i, hi⟩ := hex
    exact ⟨coordMap i, ⟨coordMap i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩, hi⟩
  have hcl : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let fK : C(K, ℝ) := ⟨fun x => f x.1, f.continuous.comp continuous_subtype_val⟩
  have hfK_mem : fK ∈ closure (A : Set C(K, ℝ)) := by
    have : fK ∈ A.topologicalClosure := by rw [hcl]; trivial
    exact this
  obtain ⟨g, hgA, hgf⟩ := Metric.mem_closure_iff.mp hfK_mem (ε / 2) (half_pos hε)
  -- Approximate any element of A by RatPoly3 uniformly on K
  have hA_approx : ∀ h : C(K, ℝ), h ∈ A → ∀ δ : ℝ, 0 < δ →
      ∃ p : RatPoly3, ∀ x : K, |p.eval x.1 - h x| < δ := by
    intro h hh
    refine Algebra.adjoin_induction (p := fun h _ => ∀ δ : ℝ, 0 < δ →
        ∃ p : RatPoly3, ∀ x : K, |p.eval x.1 - h x| < δ) ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨i, rfl⟩ δ hδ
      exact ⟨RatPoly3.coord i, fun x => by simp [RatPoly3.eval, coordMap, hδ]⟩
    · intro r δ hδ
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self r hδ)
      refine ⟨RatPoly3.const q, fun x => ?_⟩
      simp only [RatPoly3.eval, Algebra.algebraMap_eq_smul_one, ContinuousMap.coe_smul,
        ContinuousMap.coe_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · intro h₁ h₂ _ _ ih₁ ih₂ δ hδ
      obtain ⟨p₁, hp₁⟩ := ih₁ (δ / 2) (half_pos hδ)
      obtain ⟨p₂, hp₂⟩ := ih₂ (δ / 2) (half_pos hδ)
      refine ⟨RatPoly3.add p₁ p₂, fun x => ?_⟩
      change |(p₁.eval x.1 + p₂.eval x.1) - (h₁ x + h₂ x)| < δ
      have h1 := hp₁ x; have h2 := hp₂ x
      have htri := abs_add_le (p₁.eval x.1 - h₁ x) (p₂.eval x.1 - h₂ x)
      have heq : (p₁.eval x.1 + p₂.eval x.1) - (h₁ x + h₂ x) =
          (p₁.eval x.1 - h₁ x) + (p₂.eval x.1 - h₂ x) := by ring
      rw [heq]; linarith
    · intro h₁ h₂ _ _ ih₁ ih₂ δ hδ
      let B₁ : ℝ := ‖h₁‖ + 1
      let B₂ : ℝ := ‖h₂‖ + 1
      have hB1 : ∀ x : K, |h₁ x| ≤ B₁ := fun x => by
        have := ContinuousMap.norm_coe_le_norm h₁ x
        rw [Real.norm_eq_abs] at this; dsimp [B₁]; linarith
      have hB2 : ∀ x : K, |h₂ x| ≤ B₂ := fun x => by
        have := ContinuousMap.norm_coe_le_norm h₂ x
        rw [Real.norm_eq_abs] at this; dsimp [B₂]; linarith
      have hB1_pos : 0 < B₁ := by dsimp [B₁]; linarith [norm_nonneg h₁]
      have hB2_pos : 0 < B₂ := by dsimp [B₂]; linarith [norm_nonneg h₂]
      let δ' : ℝ := min 1 (δ / (2 * (B₁ + B₂ + 1)))
      have hδ' : 0 < δ' := lt_min zero_lt_one (by positivity)
      obtain ⟨p₁, hp₁⟩ := ih₁ δ' hδ'
      obtain ⟨p₂, hp₂⟩ := ih₂ δ' hδ'
      refine ⟨RatPoly3.mul p₁ p₂, fun x => ?_⟩
      change |p₁.eval x.1 * p₂.eval x.1 - h₁ x * h₂ x| < δ
      have h1 := hp₁ x; have h2 := hp₂ x
      have hp2_bdd : |p₂.eval x.1| ≤ B₂ + 1 := by
        have htri := abs_sub_le (p₂.eval x.1) (h₂ x) 0
        simp only [sub_zero] at htri
        have hδ1 : δ' ≤ 1 := min_le_left _ _
        linarith [hB2 x]
      have hsplit : p₁.eval x.1 * p₂.eval x.1 - h₁ x * h₂ x =
          (p₁.eval x.1 - h₁ x) * p₂.eval x.1 + h₁ x * (p₂.eval x.1 - h₂ x) := by ring
      rw [hsplit]
      have htri := abs_add_le ((p₁.eval x.1 - h₁ x) * p₂.eval x.1) (h₁ x * (p₂.eval x.1 - h₂ x))
      rw [abs_mul, abs_mul] at htri
      have hterm1 : |p₁.eval x.1 - h₁ x| * |p₂.eval x.1| ≤ δ' * (B₂ + 1) :=
        mul_le_mul h1.le hp2_bdd (abs_nonneg _) hδ'.le
      have hterm2 : |h₁ x| * |p₂.eval x.1 - h₂ x| ≤ B₁ * δ' :=
        mul_le_mul (hB1 x) h2.le (abs_nonneg _) hB1_pos.le
      have hsum : δ' * (B₂ + 1) + B₁ * δ' = δ' * (B₁ + B₂ + 1) := by ring
      have hδ'_le : δ' ≤ δ / (2 * (B₁ + B₂ + 1)) := min_le_right _ _
      have hfin : δ' * (B₁ + B₂ + 1) ≤ δ / 2 := by
        calc δ' * (B₁ + B₂ + 1) ≤ (δ / (2 * (B₁ + B₂ + 1))) * (B₁ + B₂ + 1) :=
              mul_le_mul_of_nonneg_right hδ'_le (by linarith)
          _ = δ / 2 := by field_simp
      linarith
  obtain ⟨p, hp⟩ := hA_approx g hgA (ε / 2) (half_pos hε)
  refine ⟨p, fun x => ?_⟩
  by_cases hxK : x ∈ K
  · have hfg_x : |g ⟨x, hxK⟩ - f x| < ε / 2 := by
      have h1 : dist (g ⟨x, hxK⟩) (fK ⟨x, hxK⟩) ≤ dist g fK :=
        ContinuousMap.dist_apply_le_dist (⟨x, hxK⟩ : K)
      rw [dist_comm] at hgf
      have h2 : dist (g ⟨x, hxK⟩) (fK ⟨x, hxK⟩) < ε / 2 := lt_of_le_of_lt h1 hgf
      simpa [Real.dist_eq, fK] using h2
    have hpf_x : |p.eval x - f x| < ε := by
      have h1 := hp ⟨x, hxK⟩
      have htri := abs_sub_le (p.eval x) (g ⟨x, hxK⟩) (f x)
      linarith
    have hf_eq : f x = f x * (cubeBump M : E3 → ℝ) x := by
      by_cases hxM : x ∈ cube (M : ℝ)
      · have hB : x ∈ Metric.closedBall (0 : E3) (Real.sqrt 3 * ((M : ℝ) + 1)) := by
          have := Analysis3D.cube_subset_closedBall (M : ℝ) (Nat.cast_nonneg M) hxM
          exact Metric.closedBall_subset_closedBall (by nlinarith [Real.sqrt_nonneg 3]) this
        have h1 : (cubeBump M : E3 → ℝ) x = 1 := (cubeBump M).one_of_mem_closedBall hB
        rw [h1, mul_one]
      · have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hxM (hf hm))
        simp [hf0]
    rw [denseTest_apply, hf_eq, ← sub_mul, abs_mul, abs_of_nonneg ((cubeBump M).nonneg' x)]
    calc |p.eval x - f x| * (cubeBump M : E3 → ℝ) x
        ≤ |p.eval x - f x| * 1 :=
          mul_le_mul_of_nonneg_left ((cubeBump M).le_one) (abs_nonneg _)
      _ = |p.eval x - f x| := mul_one _
      _ < ε := hpf_x
  · have hdt0 : denseTest M p x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hxK (denseTest_tsupport_subset M p hm))
    have hf0 : f x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hxK <| by
        have := hf hm; change supNorm x ≤ 2 * (M : ℝ) + 3
        change supNorm x ≤ (M : ℝ) at this; linarith)
    simp [hdt0, hf0, hε]

/-- Abstract probability telescoping difference bound for products of `d` random variables. -/
private lemma abs_integral_prod_sub_prod_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {a b : Fin d → Ω → ℝ} {C₂ C_d δ : ℝ}
    (hC₂ : 0 ≤ C₂) (hCd : 0 ≤ C_d) (hδ : 0 ≤ δ)
    (ha_meas : ∀ j, AEStronglyMeasurable (a j) μ)
    (hb_meas : ∀ j, AEStronglyMeasurable (b j) μ)
    (hdiff_int : ∀ r, Integrable (fun ω => (a r ω - b r ω) ^ 2) μ)
    (hdiff_bdd : ∀ r, ∫ ω, (a r ω - b r ω) ^ 2 ∂μ ≤ C₂ * δ ^ 2)
    (ha_int : ∀ j, Integrable (fun ω => (a j ω) ^ (2 * d)) μ)
    (hb_int : ∀ j, Integrable (fun ω => (b j ω) ^ (2 * d)) μ)
    (ha_bdd : ∀ j, ∫ ω, (a j ω) ^ (2 * d) ∂μ ≤ C_d)
    (hb_bdd : ∀ j, ∫ ω, (b j ω) ^ (2 * d) ∂μ ≤ C_d) :
    |(∫ ω, ∏ j : Fin d, a j ω ∂μ) - (∫ ω, ∏ j : Fin d, b j ω ∂μ)| ≤
      (d : ℝ) * Real.sqrt (1 + (d : ℝ) * C_d) * Real.sqrt C₂ * δ := by
  -- Helper: Cauchy-Schwarz on L²
  have hCS : ∀ (u v : Ω → ℝ), Integrable (fun ω => (u ω) ^ 2) μ → Integrable (fun ω => (v ω) ^ 2) μ →
      AEStronglyMeasurable u μ → AEStronglyMeasurable v μ →
      Integrable (fun ω => u ω * v ω) μ ∧
      |∫ ω, u ω * v ω ∂μ| ≤ Real.sqrt (∫ ω, (u ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (v ω) ^ 2 ∂μ) := by
    intro u v hu hv hum hvm
    have huv_int : Integrable (fun ω => u ω * v ω) μ := by
      refine (hu.add hv).mono' (hum.mul hvm) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      simp only [Pi.add_apply]
      have : 0 ≤ (|u ω| - |v ω|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (u ω), sq_abs (v ω), mul_nonneg (abs_nonneg (u ω)) (abs_nonneg (v ω))]
    refine ⟨huv_int, ?_⟩
    set A := Real.sqrt (∫ ω, (u ω) ^ 2 ∂μ)
    set B := Real.sqrt (∫ ω, (v ω) ^ 2 ∂μ)
    have hAnn : 0 ≤ ∫ ω, (u ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hBnn : 0 ≤ ∫ ω, (v ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hI : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ ω, (u ω) ^ 2 ∂μ) + 2 * t * (∫ ω, u ω * v ω ∂μ) +
        (∫ ω, (v ω) ^ 2 ∂μ) := fun t => by
      have hnn : 0 ≤ ∫ ω, (t * u ω + v ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun ω => (t * u ω + v ω) ^ 2) =
          fun ω => (t ^ 2 * (u ω) ^ 2 + 2 * t * (u ω * v ω)) + (v ω) ^ 2 := by funext ω; ring
      have h1 : Integrable (fun ω => t ^ 2 * (u ω) ^ 2) μ := hu.const_mul _
      have h2 : Integrable (fun ω => 2 * t * (u ω * v ω)) μ := huv_int.const_mul _
      have h12 : Integrable (fun ω => t ^ 2 * (u ω) ^ 2 + 2 * t * (u ω * v ω)) μ := h1.add h2
      rw [hexp, integral_add h12 hv, integral_add h1 h2, integral_const_mul,
        integral_const_mul] at hnn
      exact hnn
    have hsq : (∫ ω, u ω * v ω ∂μ) ^ 2 ≤ (∫ ω, (u ω) ^ 2 ∂μ) * (∫ ω, (v ω) ^ 2 ∂μ) := by
      by_cases hA0 : ∫ ω, (u ω) ^ 2 ∂μ = 0
      · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * (∫ ω, u ω * v ω ∂μ) + (∫ ω, (v ω) ^ 2 ∂μ) := fun t => by
          simpa [hA0] using hI t
        have hzero : ∫ ω, u ω * v ω ∂μ = 0 := by
          by_contra hne
          have h1 := hlin (-((∫ ω, (v ω) ^ 2 ∂μ) + 1) / (2 * (∫ ω, u ω * v ω ∂μ)))
          have hcalc : 2 * (-((∫ ω, (v ω) ^ 2 ∂μ) + 1) / (2 * (∫ ω, u ω * v ω ∂μ))) *
              (∫ ω, u ω * v ω ∂μ) = -((∫ ω, (v ω) ^ 2 ∂μ) + 1) := by field_simp
          linarith
        rw [hzero, hA0]; simp
      · have hApos : 0 < ∫ ω, (u ω) ^ 2 ∂μ := lt_of_le_of_ne hAnn (Ne.symm hA0)
        have h1 := hI (-(∫ ω, u ω * v ω ∂μ) / (∫ ω, (u ω) ^ 2 ∂μ))
        have h2 := mul_nonneg h1 hApos.le
        have hcalc : ((-(∫ ω, u ω * v ω ∂μ) / (∫ ω, (u ω) ^ 2 ∂μ)) ^ 2 * (∫ ω, (u ω) ^ 2 ∂μ) +
            2 * (-(∫ ω, u ω * v ω ∂μ) / (∫ ω, (u ω) ^ 2 ∂μ)) * (∫ ω, u ω * v ω ∂μ) +
            (∫ ω, (v ω) ^ 2 ∂μ)) * (∫ ω, (u ω) ^ 2 ∂μ) =
            (∫ ω, (u ω) ^ 2 ∂μ) * (∫ ω, (v ω) ^ 2 ∂μ) - (∫ ω, u ω * v ω ∂μ) ^ 2 := by
          field_simp; ring
        linarith
    rw [← Real.sqrt_mul hAnn]
    exact Real.abs_le_sqrt hsq
  -- Product integrability
  have hprod_int : ∀ (c : Fin d → Ω → ℝ), (∀ j, AEStronglyMeasurable (c j) μ) →
      (∀ j, Integrable (fun ω => (c j ω) ^ (2 * d)) μ) →
      Integrable (fun ω => ∏ j : Fin d, c j ω) μ := by
    intro c hcm hci
    have hsq_dom : Integrable (fun ω => 1 + ∑ j : Fin d, (c j ω) ^ (2 * d)) μ :=
      (integrable_const 1).add (integrable_sum' fun j _ => hci j)
    have hprod_meas : AEStronglyMeasurable (fun ω => ∏ j : Fin d, c j ω) μ := by
      have h : ∀ s : Finset (Fin d), AEStronglyMeasurable (fun ω => ∏ j ∈ s, c j ω) μ := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [aestronglyMeasurable_const]
        | insert j s hj ih =>
          have heq : (fun ω => ∏ k ∈ insert j s, c k ω) = fun ω => c j ω * ∏ k ∈ s, c k ω := by
            funext ω; exact Finset.prod_insert hj
          rw [heq]; exact (hcm j).mul ih
      exact h Finset.univ
    refine ((integrable_const (1 : ℝ)).add hsq_dom).mono' hprod_meas (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    have h1 := prod_sq_le_one_add_sum_pow (fun j => c j ω)
    have h2 : 0 ≤ (|∏ j : Fin d, c j ω| - 1) ^ 2 := sq_nonneg _
    have h3 : |∏ j : Fin d, c j ω| ^ 2 = (∏ j : Fin d, c j ω) ^ 2 := sq_abs _
    nlinarith [h1, h2, h3]
  -- Telescoping identity for Fin d
  let rest (r : Fin d) (ω : Ω) : ℝ :=
    ∏ j : Fin d, if j < r then a j ω else if r < j then b j ω else 1
  have htelescope : ∀ ω : Ω,
      (∏ j : Fin d, a j ω) - (∏ j : Fin d, b j ω) =
      ∑ r : Fin d, (a r ω - b r ω) * rest r ω := by
    intro ω
    have hprefix : ∀ k : ℕ, (hk : k ≤ d) →
        (∏ j : Fin d, if j.val < k then a j ω else b j ω) - (∏ j : Fin d, b j ω) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin d => r.val < k), (a r ω - b r ω) * rest r ω := by
      intro k
      induction k with
      | zero =>
        intro _; simp
      | succ k ih =>
        intro hk
        have hstep :
            (∏ j : Fin d, if j.val < k + 1 then a j ω else b j ω) -
            (∏ j : Fin d, if j.val < k then a j ω else b j ω) =
            (a ⟨k, hk⟩ ω - b ⟨k, hk⟩ ω) * rest ⟨k, hk⟩ ω := by
          let r₀ : Fin d := ⟨k, hk⟩
          have h1 : (∏ j : Fin d, if j.val < k + 1 then a j ω else b j ω) =
              a r₀ ω * ∏ j ∈ Finset.univ.erase r₀, (if j.val < k + 1 then a j ω else b j ω) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
            simp [r₀]
          have h2 : (∏ j : Fin d, if j.val < k then a j ω else b j ω) =
              b r₀ ω * ∏ j ∈ Finset.univ.erase r₀, (if j.val < k then a j ω else b j ω) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
            simp [r₀]
          have h3 : rest r₀ ω =
              ∏ j ∈ Finset.univ.erase r₀, (if j.val < k then a j ω else b j ω) := by
            dsimp only [rest]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
            have hself : (if r₀ < r₀ then a r₀ ω else if r₀ < r₀ then b r₀ ω else 1) = 1 := by simp
            rw [hself, one_mul]
            refine Finset.prod_congr rfl fun j hj => ?_
            have hne : j ≠ r₀ := (Finset.mem_erase.mp hj).1
            have hval_ne : j.val ≠ k := fun h => hne (Fin.ext h)
            by_cases hlt : j.val < k
            · have hlt' : j < r₀ := hlt
              simp [hlt, hlt']
            · have hgt' : r₀ < j := by change k < j.val; omega
              have hnotlt : ¬ j < r₀ := not_lt.mpr hgt'.le
              simp [hlt, hnotlt, hgt']
          have h4 : ∏ j ∈ Finset.univ.erase r₀, (if j.val < k + 1 then a j ω else b j ω) =
              ∏ j ∈ Finset.univ.erase r₀, (if j.val < k then a j ω else b j ω) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have hiff : j.val < k + 1 ↔ j.val < k := by omega
            simp [hiff]
          rw [h1, h2, h4, ← sub_mul, ← h3]
        have hfilt : Finset.univ.filter (fun r : Fin d => r.val < k + 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter (fun r : Fin d => r.val < k)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have hnotmem : (⟨k, hk⟩ : Fin d) ∉ Finset.univ.filter (fun r : Fin d => r.val < k) := by
          simp
        rw [hfilt, Finset.sum_insert hnotmem, ← ih (Nat.le_of_succ_le hk)]
        linarith
    have hfull := hprefix d le_rfl
    have h1 : (∏ j : Fin d, if j.val < d then a j ω else b j ω) = ∏ j : Fin d, a j ω :=
      Finset.prod_congr rfl fun j _ => by simp [j.isLt]
    have h2 : Finset.univ.filter (fun r : Fin d => r.val < d) = Finset.univ := by
      ext r; simp [r.isLt]
    rw [h1, h2] at hfull
    exact hfull
  -- Bound each term in the telescope via Cauchy-Schwarz
  have hrest_sq : ∀ r : Fin d,
      Integrable (fun ω => (rest r ω) ^ 2) μ ∧
      AEStronglyMeasurable (rest r) μ ∧
      ∫ ω, (rest r ω) ^ 2 ∂μ ≤ 1 + (d : ℝ) * C_d := by
    intro r
    let c (j : Fin d) (ω : Ω) : ℝ := if j < r then a j ω else if r < j then b j ω else 1
    have hcm : ∀ j, AEStronglyMeasurable (c j) μ := fun j => by
      dsimp only [c]; split_ifs
      · exact ha_meas j
      · exact hb_meas j
      · exact aestronglyMeasurable_const
    have hci : ∀ j, Integrable (fun ω => (c j ω) ^ (2 * d)) μ := fun j => by
      dsimp only [c]; split_ifs
      · exact ha_int j
      · exact hb_int j
      · simpa using integrable_const (1 : ℝ)
    have hcbdd : ∀ j, ∫ ω, (c j ω) ^ (2 * d) ∂μ ≤ max 1 C_d := fun j => by
      -- Better: bound directly by a_j^(2d) or b_j^(2d), wait for j = r, c r = 1!
      -- Wait: if j = r, c r ^ (2d) = 1 which could exceed C_d! Instead bound without j = r!
      dsimp only [c]; split_ifs
      · exact (ha_bdd j).trans (le_max_right _ _)
      · exact (hb_bdd j).trans (le_max_right _ _)
      · simp [le_max_left]
    -- Even better: for rest r, the j = r factor is 1, so rest r is a product over Finset.univ.erase r!
    have hrest_pt : ∀ ω, (rest r ω) ^ 2 ≤
        1 + ∑ j ∈ Finset.univ.erase r, (c j ω) ^ (2 * d) := by
      intro ω
      have heq : rest r ω = ∏ j ∈ Finset.univ.erase r, c j ω := by
        dsimp only [rest, c]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        simp
      rw [heq]
      by_cases hne : (Finset.univ.erase r).Nonempty
      · obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.univ.erase r) (fun j => |c j ω|) hne
        have hcard : (Finset.univ.erase r).card ≤ d := by
          have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin d))) (a := r)
          simpa using this
        have hprod : |∏ j ∈ Finset.univ.erase r, c j ω| ≤ (max 1 |c j₀ ω|) ^ d := by
          rw [Finset.abs_prod]
          have h1 : ∀ s : Finset (Fin d), s ⊆ Finset.univ.erase r →
              ∏ j ∈ s, |c j ω| ≤ ∏ _j ∈ s, max 1 |c j₀ ω| := by
            intro s hs
            induction s using Finset.induction_on with
            | empty => simp
            | insert x s hx ih =>
              rw [Finset.prod_insert hx, Finset.prod_insert hx]
              refine mul_le_mul ((hmax x (hs (Finset.mem_insert_self x s))).trans (le_max_right _ _))
                (ih fun y hy => hs (Finset.mem_insert_of_mem hy))
                (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
          calc ∏ j ∈ Finset.univ.erase r, |c j ω|
              ≤ (max 1 |c j₀ ω|) ^ (Finset.univ.erase r).card := by
                simpa using h1 (Finset.univ.erase r) Subset.rfl
            _ ≤ (max 1 |c j₀ ω|) ^ d :=
                pow_le_pow_right₀ (le_max_left _ _) hcard
        have hsq : (∏ j ∈ Finset.univ.erase r, c j ω) ^ 2 ≤ (max 1 |c j₀ ω|) ^ (2 * d) := by
          have := pow_le_pow_left₀ (abs_nonneg _) hprod 2
          rw [sq_abs, ← pow_mul, mul_comm d 2] at this
          exact this
        have hmax_le : (max 1 |c j₀ ω|) ^ (2 * d) ≤ 1 + (c j₀ ω) ^ (2 * d) := by
          rcases le_total 1 |c j₀ ω| with h | h
          · rw [max_eq_right h, pow_mul, sq_abs, ← pow_mul]
            linarith
          · rw [max_eq_left h, one_pow]
            linarith [show 0 ≤ (c j₀ ω) ^ (2 * d) by rw [pow_mul]; positivity]
        have hsingle : (c j₀ ω) ^ (2 * d) ≤ ∑ j ∈ Finset.univ.erase r, (c j ω) ^ (2 * d) :=
          Finset.single_le_sum (f := fun j => (c j ω) ^ (2 * d))
            (fun j _ => by rw [pow_mul]; positivity) hj₀
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hrm : AEStronglyMeasurable (rest r) μ := by
      have h : ∀ s : Finset (Fin d), AEStronglyMeasurable (fun ω => ∏ j ∈ s, c j ω) μ := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [aestronglyMeasurable_const]
        | insert j s hj ih =>
          have heq : (fun ω => ∏ k ∈ insert j s, c k ω) = fun ω => c j ω * ∏ k ∈ s, c k ω := by
            funext ω; exact Finset.prod_insert hj
          rw [heq]; exact (hcm j).mul ih
      exact h Finset.univ
    have hdom : Integrable (fun ω => 1 + ∑ j ∈ Finset.univ.erase r, (c j ω) ^ (2 * d)) μ :=
      (integrable_const 1).add (integrable_sum' fun j _ => hci j)
    have hsq_int : Integrable (fun ω => (rest r ω) ^ 2) μ :=
      hdom.mono' (hrm.pow 2) (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hrest_pt ω)
    refine ⟨hsq_int, hrm, ?_⟩
    calc ∫ ω, (rest r ω) ^ 2 ∂μ
        ≤ ∫ ω, (1 + ∑ j ∈ Finset.univ.erase r, (c j ω) ^ (2 * d)) ∂μ :=
          integral_mono hsq_int hdom hrest_pt
      _ = 1 + ∑ j ∈ Finset.univ.erase r, ∫ ω, (c j ω) ^ (2 * d) ∂μ := by
          rw [integral_add (integrable_const 1) (integrable_sum' fun j _ => hci j),
            integral_const, probReal_univ, one_smul, integral_sum' fun j _ => hci j]
      _ ≤ 1 + ∑ _j ∈ Finset.univ.erase r, C_d := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
          have hne : j ≠ r := (Finset.mem_erase.mp hj).1
          dsimp only [c]
          split_ifs with h1 h2
          · exact ha_bdd j
          · exact hb_bdd j
          · exfalso; exact hne (le_antisymm (not_lt.mp h2) (not_lt.mp h1))
      _ = 1 + ((Finset.univ.erase r).card : ℝ) * C_d := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 + (d : ℝ) * C_d := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hCd)
          have hle : (Finset.univ.erase r).card ≤ d := by
            have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin d))) (a := r)
            simpa using this
          exact_mod_cast hle
  have hterm_int : ∀ r : Fin d, Integrable (fun ω => (a r ω - b r ω) * rest r ω) μ := fun r =>
    (hCS _ _ (hdiff_int r) (hrest_sq r).1 ((ha_meas r).sub (hb_meas r)) (hrest_sq r).2.1).1
  rw [← integral_sub (hprod_int a ha_meas ha_int) (hprod_int b hb_meas hb_int)]
  have hfun_eq : (fun ω => (∏ j : Fin d, a j ω) - (∏ j : Fin d, b j ω)) =
      fun ω => ∑ r : Fin d, (a r ω - b r ω) * rest r ω := funext htelescope
  rw [hfun_eq, integral_sum' fun r _ => hterm_int r]
  calc |∑ r : Fin d, ∫ ω, (a r ω - b r ω) * rest r ω ∂μ|
      ≤ ∑ r : Fin d, |∫ ω, (a r ω - b r ω) * rest r ω ∂μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin d, (Real.sqrt (1 + (d : ℝ) * C_d) * Real.sqrt C₂ * δ) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hcs := (hCS _ _ (hdiff_int r) (hrest_sq r).1
          ((ha_meas r).sub (hb_meas r)) (hrest_sq r).2.1).2
        have h1 : Real.sqrt (∫ ω, (a r ω - b r ω) ^ 2 ∂μ) ≤ Real.sqrt C₂ * δ := by
          calc Real.sqrt (∫ ω, (a r ω - b r ω) ^ 2 ∂μ)
              ≤ Real.sqrt (C₂ * δ ^ 2) := Real.sqrt_le_sqrt (hdiff_bdd r)
            _ = Real.sqrt C₂ * δ := by rw [Real.sqrt_mul hC₂, Real.sqrt_sq hδ]
        have h2 : Real.sqrt (∫ ω, (rest r ω) ^ 2 ∂μ) ≤ Real.sqrt (1 + (d : ℝ) * C_d) :=
          Real.sqrt_le_sqrt (hrest_sq r).2.2
        calc |∫ ω, (a r ω - b r ω) * rest r ω ∂μ|
            ≤ Real.sqrt (∫ ω, (a r ω - b r ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (rest r ω) ^ 2 ∂μ) := hcs
          _ ≤ (Real.sqrt C₂ * δ) * Real.sqrt (1 + (d : ℝ) * C_d) :=
              mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
          _ = Real.sqrt (1 + (d : ℝ) * C_d) * Real.sqrt C₂ * δ := by ring
    _ = (d : ℝ) * Real.sqrt (1 + (d : ℝ) * C_d) * Real.sqrt C₂ * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Single-monomial `FieldPoly` representing `∏ j : Fin d, ξ (f j)`. -/
private def monomialPoly (d : ℕ) (f : Fin d → RealTest) : FieldPoly where
  terms := 1
  coeff := fun _ => 1
  deg := fun _ => d
  tests := fun _ j => f j

private lemma monomialPoly_eval (d : ℕ) (f : Fin d → RealTest) (ξ : TemperedField) :
    (monomialPoly d f).eval ξ = ∏ j : Fin d, ξ (f j) := by
  change ∑ _ : Fin 1, (1 : ℝ) * ∏ j : Fin d, ξ (f j) = ∏ j : Fin d, ξ (f j)
  simp

private lemma monomialPoly_evalLat (n halfL d : ℕ) (f : Fin d → RealTest) (φ : LatSite n halfL → ℝ) :
    evalLatPoly n halfL (monomialPoly d f) φ = ∏ j : Fin d, latticeSmear n halfL (f j) φ := by
  change ∑ _ : Fin 1, (1 : ℝ) * ∏ j : Fin d, latticeSmear n halfL (f j) φ =
    ∏ j : Fin d, latticeSmear n halfL (f j) φ
  simp

/-- Integrability for arbitrary compact polynomial observables of the critical field. -/
theorem critical_poly_integrable (S : Phi4Setup) (hZ : ZhaoInputs S)
    (hH : HuangInputs S) (hG : Goel287Inputs S)
    (P : FieldPoly) (hsupp : ∀ k j, HasCompactSupport (P.tests k j : E3 → ℝ)) :
    Integrable P.eval S.criticalLaw.toMeasure := by
  let I := Σ k : Fin P.terms, Fin (P.deg k)
  have hc : IsCompact (⋃ i : I, tsupport (P.tests i.1 i.2 : E3 → ℝ)) :=
    isCompact_iUnion fun i => (hsupp i.1 i.2).isCompact
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall (0 : E3)
  have hsub : ∀ k j, tsupport (P.tests k j : E3 → ℝ) ⊆ cube (max 1 r) := by
    intro k j
    refine (subset_iUnion (fun i : I => tsupport (P.tests i.1 i.2 : E3 → ℝ)) ⟨k,j⟩).trans ?_
    exact hr.trans ((Metric.closedBall_subset_closedBall (le_max_right _ _)).trans
      (Analysis3D.closedBall_subset_cube _))
  obtain ⟨_, _, _, _, hI, _⟩ := poly_moment_transfer S hZ hH hG P (le_max_left 1 r)
    (fun k j => ⟨hsupp k j, hsub k j⟩)
  exact hI

/-- Exact uniform `L^{2p}` bound on `S.criticalLaw` for any compactly supported test `h`
supported in `cube R` with `∀ x, |h x| ≤ M` (passed from `lattice_smear_L2p_bound_signed`). -/
private lemma criticalLaw_smear_L2p_bound (S : Phi4Setup)
    (hZ : ZhaoInputs S) (hH : HuangInputs S) (hG : Goel287Inputs S)
    {R M : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M) (p : ℕ) (h : RealTest)
    (hh_comp : HasCompactSupport (h : E3 → ℝ))
    (hh_supp : tsupport (h : E3 → ℝ) ⊆ cube R)
    (hh_bdd : ∀ x : E3, |h x| ≤ M) :
    let K_R : ℝ := (2 * (R + 1)) ^ 3 *
      ((hZ.C_Z / hZ.c_Z) * (2 * R + 1) ^ 2 + (2 * (2 * R + 1)) ^ 3 * (hZ.C_Z ^ 2 / hZ.c_Z))
    Integrable (fun ξ : TemperedField => (ξ h) ^ (2 * p)) S.criticalLaw.toMeasure ∧
    ∫ ξ : TemperedField, (ξ h) ^ (2 * p) ∂S.criticalLaw.toMeasure ≤
      (2 : ℝ) ^ (2 * p + 1) * (Nat.doubleFactorial (2 * p - 1) : ℝ) * (M ^ 2 * K_R) ^ p := by
  dsimp only
  let P : FieldPoly := monomialPoly (2 * p) (fun _ => h)
  have hP_eval : ∀ ξ : TemperedField, P.eval ξ = (ξ h) ^ (2 * p) := fun ξ => by
    rw [monomialPoly_eval]; simp
  have hP_lat : ∀ n halfL φ, evalLatPoly n halfL P φ = (latticeSmear n halfL h φ) ^ (2 * p) :=
    fun n halfL φ => by rw [monomialPoly_evalLat]; simp
  obtain ⟨k₀, _, _, htorus_k, hInt, _, _, htend_k⟩ :=
    poly_moment_transfer S hZ hH hG P hR (fun _ _ => ⟨hh_comp, hh_supp⟩)
  obtain ⟨halfL₀, htorus⟩ := hZ.torus_comp
  obtain ⟨k_R, hk_R⟩ : ∃ k_R : ℕ, 20 * R + 10 ≤ (2 : ℝ) ^ (k_R + 1) := by
    obtain ⟨m, hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
      |>.eventually_ge_atTop (20 * R + 10)).exists
    exact ⟨m, hm.trans (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) m])⟩
  refine ⟨by simpa only [funext hP_eval] using hInt, ?_⟩
  have hbound_k : ∀ᶠ k in atTop,
      ∫ ξ, P.eval ξ ∂(S.torusLaw k S.mu_c).toMeasure ≤
        (2 : ℝ) ^ (2 * p + 1) * (Nat.doubleFactorial (2 * p - 1) : ℝ) *
          (M ^ 2 * ((2 * (R + 1)) ^ 3 *
            ((hZ.C_Z / hZ.c_Z) * (2 * R + 1) ^ 2 + (2 * (2 * R + 1)) ^ 3 * (hZ.C_Z ^ 2 / hZ.c_Z)))) ^ p := by
    refine Filter.eventually_atTop.mpr ⟨max k₀ (max (halfL₀ + 1) k_R), fun k hk => ?_⟩
    have hk0 : k₀ ≤ k := le_trans (le_max_left _ _) hk
    have hk_hL : halfL₀ ≤ dyadicHalf k := by
      have h1 : halfL₀ + 1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
      have h2 : k < 2 ^ k := Nat.lt_two_pow_self
      unfold dyadicHalf; omega
    have hRL : 2 * R + 1 ≤ (evenSide (dyadicHalf k) : ℝ) / 10 := by
      have hkR : k_R ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
      rw [evenSide_dyadicHalf_real]
      have hpow : (2 : ℝ) ^ (k_R + 1) ≤ (2 : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    obtain ⟨n₀, hn₀⟩ := htorus (dyadicHalf k) hk_hL
    refine le_of_tendsto (htorus_k k hk0).2.2 ?_
    refine Filter.eventually_atTop.mpr ⟨max 1 n₀, fun n hn => ?_⟩
    simp_rw [hP_lat]
    exact lattice_smear_L2p_bound_signed hZ hH (le_trans (le_max_left 1 n₀) hn) hR hM hRL
      (hn₀ n (le_trans (le_max_right 1 n₀) hn)).1
      (hn₀ n (le_trans (le_max_right 1 n₀) hn)).2.1
      p (fun u => h (sitePos n (dyadicHalf k) u))
      (fun u => hh_bdd _) (fun u hu => hh_supp (subset_tsupport _ hu))
  simpa only [funext hP_eval] using le_of_tendsto htend_k hbound_k

/-- Stage B1: Universal diagonal sequence `(k_seq₀, n_seq₀)` realizing `hlattice_diag` for ALL
compactly supported `FieldPoly` (and any further `StrictMono` subsequence inherits this). -/
private lemma exists_universal_diag_seq (S : Phi4Setup)
    (hZ : ZhaoInputs S) (hH : HuangInputs S) (hG : Goel287Inputs S) :
    ∃ (k_seq n_seq : ℕ → ℕ),
      StrictMono k_seq ∧
      StrictMono n_seq ∧
      (∀ m, 1 ≤ n_seq m) ∧
      (∀ m, (∀ u : LatSite (n_seq m) (dyadicHalf (k_seq m)),
              0 ≤ S.S_lat (n_seq m) (dyadicHalf (k_seq m)) u) ∧
            (∀ x : E3, supNorm x ≤ (evenSide (dyadicHalf (k_seq m)) : ℝ) / 10 →
              |S.S_cell (n_seq m) (dyadicHalf (k_seq m)) x - S.G_a_cell (n_seq m) x| ≤
                hZ.C_Z * S.A_a (n_seq m) (evenSide (dyadicHalf (k_seq m)) : ℝ))) ∧
      (∀ (P : FieldPoly), (∀ k j, HasCompactSupport (P.tests k j : E3 → ℝ)) →
        Tendsto
          (fun m => ∫ φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) P φ
            ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))))
          atTop (𝓝 (∫ ξ, P.eval ξ ∂S.criticalLaw.toMeasure))) := by
  obtain ⟨halfL₀, htorus⟩ := hZ.torus_comp
  let MonIdx := Σ d : ℕ, Fin d → (ℕ × RatPoly3)
  haveI : Nonempty MonIdx := ⟨⟨0, Fin.elim0⟩⟩
  haveI : Countable MonIdx := inferInstance
  obtain ⟨enumMon, henum_surj⟩ := exists_surjective_nat MonIdx
  let monP (i : ℕ) : FieldPoly :=
    monomialPoly (enumMon i).1 (fun j => denseTest ((enumMon i).2 j).1 ((enumMon i).2 j).2)
  have hmon_transfer : ∀ i : ℕ, ∃ k_i : ℕ,
      (∀ k, k_i ≤ k →
        Tendsto (fun n => ∫ φ, evalLatPoly n (dyadicHalf k) (monP i) φ
            ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (S.b_c n)))
          atTop (𝓝 (∫ ξ, (monP i).eval ξ ∂(S.torusLaw k S.mu_c).toMeasure))) ∧
      Tendsto (fun k => ∫ ξ, (monP i).eval ξ ∂(S.torusLaw k S.mu_c).toMeasure)
        atTop (𝓝 (∫ ξ, (monP i).eval ξ ∂S.criticalLaw.toMeasure)) := by
    intro i
    let R_i : ℝ := 1 + ∑ j : Fin (enumMon i).1, (2 * (((enumMon i).2 j).1 : ℝ) + 3)
    have hR_i : 1 ≤ R_i := by
      dsimp [R_i]
      linarith [Finset.sum_nonneg (s := Finset.univ)
        (f := fun j : Fin (enumMon i).1 => 2 * (((enumMon i).2 j).1 : ℝ) + 3)
        (fun j _ => by positivity)]
    have hsupp_i : ∀ t j, HasCompactSupport ((monP i).tests t j : E3 → ℝ) ∧
        tsupport ((monP i).tests t j : E3 → ℝ) ⊆ cube R_i := by
      intro t j
      refine ⟨denseTest_hasCompactSupport _ _, (denseTest_tsupport_subset _ _).trans fun x hx => ?_⟩
      have hsingle : 2 * (((enumMon i).2 j).1 : ℝ) + 3 ≤
          ∑ j' : Fin (enumMon i).1, (2 * (((enumMon i).2 j').1 : ℝ) + 3) :=
        Finset.single_le_sum (f := fun j' : Fin (enumMon i).1 => 2 * (((enumMon i).2 j').1 : ℝ) + 3)
          (fun j' _ => by positivity) (Finset.mem_univ j)
      change supNorm x ≤ R_i
      change supNorm x ≤ 2 * (((enumMon i).2 j).1 : ℝ) + 3 at hx
      dsimp [R_i]; linarith
    obtain ⟨k_i, _, _, htk, _, _, _, hlim⟩ := poly_moment_transfer S hZ hH hG (monP i) hR_i hsupp_i
    exact ⟨k_i, fun k hk => (htk k hk).2.2, hlim⟩
  choose k_start hk_torus hk_crit using hmon_transfer
  -- Step 1: recursively build StrictMono k_seq
  have hk_step : ∀ (m prev : ℕ), ∃ k : ℕ,
      prev < k ∧ halfL₀ + 1 ≤ k ∧
      (∀ i ≤ m, k_start i ≤ k ∧
        |∫ ξ, (monP i).eval ξ ∂(S.torusLaw k S.mu_c).toMeasure -
          ∫ ξ, (monP i).eval ξ ∂S.criticalLaw.toMeasure| < 1 / (2 * ((m : ℝ) + 1))) := by
    intro m prev
    have hex_K : ∀ i : Fin (m + 1), ∃ K : ℕ, ∀ k, K ≤ k →
        |∫ ξ, (monP i.val).eval ξ ∂(S.torusLaw k S.mu_c).toMeasure -
          ∫ ξ, (monP i.val).eval ξ ∂S.criticalLaw.toMeasure| < 1 / (2 * ((m : ℝ) + 1)) := fun i => by
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hk_crit i.val)
        (1 / (2 * ((m : ℝ) + 1))) (by positivity)
      exact ⟨K, fun k hk => by simpa [Real.dist_eq] using hK k hk⟩
    choose K_fn hK_fn using hex_K
    let k : ℕ := max (max (prev + 1) (halfL₀ + 1))
      (max (Finset.univ.sup fun i : Fin (m + 1) => k_start i.val)
           (Finset.univ.sup fun i : Fin (m + 1) => K_fn i))
    refine ⟨k, lt_of_lt_of_le (Nat.lt_succ_self prev) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_max_left _ _), fun i hi => ?_⟩
    let iF : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have h1 : k_start i ≤ k :=
      le_trans (Finset.le_sup (f := fun j : Fin (m + 1) => k_start j.val) (Finset.mem_univ iF))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have h2 : K_fn iF ≤ k :=
      le_trans (Finset.le_sup (f := fun j : Fin (m + 1) => K_fn j) (Finset.mem_univ iF))
        (le_trans (le_max_right _ _) (le_max_right _ _))
    exact ⟨h1, hK_fn iF k h2⟩
  let k_seq : ℕ → ℕ := Nat.rec
    (Classical.choose (hk_step 0 0))
    (fun m prev => Classical.choose (hk_step (m + 1) prev))
  have hk_spec : ∀ m : ℕ,
      halfL₀ + 1 ≤ k_seq m ∧
      (∀ i ≤ m, k_start i ≤ k_seq m ∧
        |∫ ξ, (monP i).eval ξ ∂(S.torusLaw (k_seq m) S.mu_c).toMeasure -
          ∫ ξ, (monP i).eval ξ ∂S.criticalLaw.toMeasure| < 1 / (2 * ((m : ℝ) + 1))) := by
    intro m; cases m with
    | zero => exact (Classical.choose_spec (hk_step 0 0)).2
    | succ m => exact (Classical.choose_spec (hk_step (m + 1) (k_seq m))).2
  have hk_mono : StrictMono k_seq :=
    strictMono_nat_of_lt_succ fun m => (Classical.choose_spec (hk_step (m + 1) (k_seq m))).1
  have hk_hL : ∀ m : ℕ, halfL₀ ≤ dyadicHalf (k_seq m) := fun m => by
    have h1 := (hk_spec m).1
    have h2 : k_seq m < 2 ^ (k_seq m) := Nat.lt_two_pow_self
    unfold dyadicHalf; omega
  -- Step 2: recursively build StrictMono n_seq
  have hn_step : ∀ (m prev : ℕ), ∃ n : ℕ,
      prev < n ∧ 1 ≤ n ∧
      (∀ u : LatSite n (dyadicHalf (k_seq m)), 0 ≤ S.S_lat n (dyadicHalf (k_seq m)) u) ∧
      (∀ x : E3, supNorm x ≤ (evenSide (dyadicHalf (k_seq m)) : ℝ) / 10 →
        |S.S_cell n (dyadicHalf (k_seq m)) x - S.G_a_cell n x| ≤
          hZ.C_Z * S.A_a n (evenSide (dyadicHalf (k_seq m)) : ℝ)) ∧
      (∀ i ≤ m,
        |∫ φ, evalLatPoly n (dyadicHalf (k_seq m)) (monP i) φ
            ∂(latticeGibbsMeasure n (dyadicHalf (k_seq m)) S.lam (S.b_c n)) -
          ∫ ξ, (monP i).eval ξ ∂(S.torusLaw (k_seq m) S.mu_c).toMeasure| <
          1 / (2 * ((m : ℝ) + 1))) := by
    intro m prev
    obtain ⟨n₀, hn₀⟩ := htorus (dyadicHalf (k_seq m)) (hk_hL m)
    have hex_N : ∀ i : Fin (m + 1), ∃ N : ℕ, ∀ n, N ≤ n →
        |∫ φ, evalLatPoly n (dyadicHalf (k_seq m)) (monP i.val) φ
            ∂(latticeGibbsMeasure n (dyadicHalf (k_seq m)) S.lam (S.b_c n)) -
          ∫ ξ, (monP i.val).eval ξ ∂(S.torusLaw (k_seq m) S.mu_c).toMeasure| <
          1 / (2 * ((m : ℝ) + 1)) := fun i => by
      have hk_ge := ((hk_spec m).2 i.val (Nat.lt_succ_iff.mp i.isLt)).1
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hk_torus i.val (k_seq m) hk_ge)
        (1 / (2 * ((m : ℝ) + 1))) (by positivity)
      exact ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
    choose N_fn hN_fn using hex_N
    let n : ℕ := max (max (prev + 1) (max 1 n₀)) (Finset.univ.sup N_fn)
    have hn0_le : n₀ ≤ n :=
      le_trans (le_max_right 1 n₀) (le_trans (le_max_right _ _) (le_max_left _ _))
    refine ⟨n, lt_of_lt_of_le (Nat.lt_succ_self prev) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_left 1 n₀) (le_trans (le_max_right _ _) (le_max_left _ _)),
      (hn₀ n hn0_le).1, (hn₀ n hn0_le).2.1, fun i hi => ?_⟩
    let iF : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    exact hN_fn iF n (le_trans (Finset.le_sup (Finset.mem_univ iF)) (le_max_right _ _))
  let n_seq : ℕ → ℕ := Nat.rec
    (Classical.choose (hn_step 0 0))
    (fun m prev => Classical.choose (hn_step (m + 1) prev))
  have hn_spec : ∀ m : ℕ,
      1 ≤ n_seq m ∧
      (∀ u : LatSite (n_seq m) (dyadicHalf (k_seq m)),
        0 ≤ S.S_lat (n_seq m) (dyadicHalf (k_seq m)) u) ∧
      (∀ x : E3, supNorm x ≤ (evenSide (dyadicHalf (k_seq m)) : ℝ) / 10 →
        |S.S_cell (n_seq m) (dyadicHalf (k_seq m)) x - S.G_a_cell (n_seq m) x| ≤
          hZ.C_Z * S.A_a (n_seq m) (evenSide (dyadicHalf (k_seq m)) : ℝ)) ∧
      (∀ i ≤ m,
        |∫ φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) (monP i) φ
            ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))) -
          ∫ ξ, (monP i).eval ξ ∂(S.torusLaw (k_seq m) S.mu_c).toMeasure| <
          1 / (2 * ((m : ℝ) + 1))) := by
    intro m; cases m with
    | zero => exact (Classical.choose_spec (hn_step 0 0)).2
    | succ m => exact (Classical.choose_spec (hn_step (m + 1) (n_seq m))).2
  have hn_mono : StrictMono n_seq :=
    strictMono_nat_of_lt_succ fun m => (Classical.choose_spec (hn_step (m + 1) (n_seq m))).1
  -- Convergence for every monP i
  have hmon_tend : ∀ i : ℕ,
      Tendsto (fun m => ∫ φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) (monP i) φ
          ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))))
        atTop (𝓝 (∫ ξ, (monP i).eval ξ ∂S.criticalLaw.toMeasure)) := by
    intro i
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨max i M₀, fun m hm => ?_⟩
    have him : i ≤ m := le_trans (le_max_left _ _) hm
    have hMm : M₀ ≤ m := le_trans (le_max_right _ _) hm
    have h1 := ((hn_spec m).2.2.2 i him)
    have h2 := ((hk_spec m).2 i him).2
    rw [Real.dist_eq]
    have htri := abs_sub_le
      (∫ φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) (monP i) φ
        ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))))
      (∫ ξ, (monP i).eval ξ ∂(S.torusLaw (k_seq m) S.mu_c).toMeasure)
      (∫ ξ, (monP i).eval ξ ∂S.criticalLaw.toMeasure)
    have hinv : 1 / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1' : 1 / ε < (m : ℝ) + 1 :=
        lt_of_lt_of_le hM₀ (by exact_mod_cast Nat.le_succ_of_le hMm)
      have := (div_lt_iff₀ hε).mp h1'
      linarith
    have hhalf : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
      field_simp; ring
    linarith
  -- Step 3: 3ε transfer to ANY compactly supported monomial, then any compactly supported FieldPoly
  have hany_mon : ∀ (d : ℕ) (f : Fin d → RealTest),
      (∀ j, HasCompactSupport (f j : E3 → ℝ)) →
      Tendsto (fun m => ∫ φ, ∏ j : Fin d, latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (f j) φ
          ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))))
        atTop (𝓝 (∫ ξ, ∏ j : Fin d, ξ (f j) ∂S.criticalLaw.toMeasure)) := by
    intro d f hf_comp
    -- Pick a single integer cube M containing all tsupport (f j)
    have hex_R : ∀ j : Fin d, ∃ r : ℝ, tsupport (f j : E3 → ℝ) ⊆ cube r := fun j => by
      obtain ⟨r, hr⟩ := (hf_comp j).isCompact.isBounded.subset_closedBall (0 : E3)
      refine ⟨max r 0, hr.trans fun x hx => ?_⟩
      change supNorm x ≤ max r 0
      exact (Analysis3D.supNorm_le_norm x).trans
        ((by simpa [Metric.mem_closedBall, dist_zero_right] using hx : ‖x‖ ≤ r).trans (le_max_left _ _))
    choose r_fn hr_fn using hex_R
    let M : ℕ := Nat.ceil (∑ j : Fin d, max (r_fn j) 0)
    have hf_M : ∀ j : Fin d, tsupport (f j : E3 → ℝ) ⊆ cube (M : ℝ) := fun j =>
      (hr_fn j).trans fun x hx => by
        change supNorm x ≤ (M : ℝ)
        change supNorm x ≤ r_fn j at hx
        have h1 : r_fn j ≤ max (r_fn j) 0 := le_max_left _ _
        have h2 : max (r_fn j) 0 ≤ ∑ j' : Fin d, max (r_fn j') 0 :=
          Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ j)
        have h3 : ∑ j' : Fin d, max (r_fn j') 0 ≤ (M : ℝ) := Nat.le_ceil _
        linarith
    let R : ℝ := 2 * (M : ℝ) + 3
    have hR : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) M]
    have hf_R : ∀ j : Fin d, tsupport (f j : E3 → ℝ) ⊆ cube R := fun j =>
      (hf_M j).trans fun x hx => by
        change supNorm x ≤ R; change supNorm x ≤ (M : ℝ) at hx; dsimp [R]; linarith
    let B : ℝ := 1 + ∑ j : Fin d, SchwartzMap.seminorm ℝ 0 0 (f j)
    have hB_pos : 0 < B := by
      dsimp [B]; linarith [Finset.sum_nonneg (s := Finset.univ)
        (f := fun j : Fin d => SchwartzMap.seminorm ℝ 0 0 (f j)) (fun j _ => apply_nonneg _ _)]
    have hf_B : ∀ j x, |f j x| ≤ B := fun j x => by
      have h1 := realTest_abs_le (f j) x
      have h2 : SchwartzMap.seminorm ℝ 0 0 (f j) ≤
          ∑ j' : Fin d, SchwartzMap.seminorm ℝ 0 0 (f j') :=
        Finset.single_le_sum (fun j' _ => apply_nonneg _ _) (Finset.mem_univ j)
      dsimp [B]; linarith
    let K_R : ℝ := (2 * (R + 1)) ^ 3 *
      ((hZ.C_Z / hZ.c_Z) * (2 * R + 1) ^ 2 + (2 * (2 * R + 1)) ^ 3 * (hZ.C_Z ^ 2 / hZ.c_Z))
    have hcZ := hZ.hc_Z; have hCZ := hZ.hC_Z
    have hKR : 0 ≤ K_R := by dsimp [K_R]; positivity
    let C₂ : ℝ := (2 : ℝ) ^ 3 * (Nat.doubleFactorial 1 : ℝ) * K_R
    let C_d : ℝ := (2 : ℝ) ^ (2 * d + 1) * (Nat.doubleFactorial (2 * d - 1) : ℝ) * (B ^ 2 * K_R) ^ d
    have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
    have hCd : 0 ≤ C_d := by dsimp [C_d]; positivity
    let L_const : ℝ := (d : ℝ) * Real.sqrt (1 + (d : ℝ) * C_d) * Real.sqrt C₂
    have hL_nn : 0 ≤ L_const := by dsimp [L_const]; positivity
    -- Find m_R such that for all m ≥ m_R, 2R + 1 ≤ evenSide (dyadicHalf (k_seq m)) / 10
    have hRL_ev : ∃ m_R : ℕ, ∀ m, m_R ≤ m →
        2 * R + 1 ≤ (evenSide (dyadicHalf (k_seq m)) : ℝ) / 10 := by
      have ht : Tendsto (fun m => (evenSide (dyadicHalf (k_seq m)) : ℝ) / 10) atTop atTop := by
        simp_rw [evenSide_dyadicHalf_real]
        have h1 : Tendsto (fun m => (2 : ℝ) ^ (k_seq m + 1)) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
            ((tendsto_add_atTop_nat 1).comp hk_mono.tendsto_atTop)
        exact h1.atTop_div_const (by norm_num)
      exact Filter.eventually_atTop.mp (ht.eventually_ge_atTop (2 * R + 1))
    obtain ⟨m_R, hm_R⟩ := hRL_ev
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min 1 (ε / (3 * (L_const + 1)))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    have hLδ : L_const * δ < ε / 3 := by
      have h1 : δ ≤ ε / (3 * (L_const + 1)) := min_le_right _ _
      calc L_const * δ ≤ L_const * (ε / (3 * (L_const + 1))) :=
            mul_le_mul_of_nonneg_left h1 hL_nn
        _ = (L_const / (L_const + 1)) * (ε / 3) := by field_simp
        _ < 1 * (ε / 3) := by
            refine mul_lt_mul_of_pos_right ?_ (by positivity)
            exact (div_lt_one (by linarith)).mpr (by linarith)
        _ = ε / 3 := one_mul _
    -- Pick p : Fin d → RatPoly3 approximating f j uniformly within δ
    have hex_p : ∀ j : Fin d, ∃ p : RatPoly3, ∀ x : E3, |denseTest M p x - f j x| < δ :=
      fun j => denseTest_approx M (f j) (hf_M j) hδ
    choose p_fn hp_fn using hex_p
    let g : Fin d → RealTest := fun j => denseTest M (p_fn j)
    have hg_B : ∀ j x, |g j x| ≤ B := fun j x => by
      have h1 := hp_fn j x
      have h2 := realTest_abs_le (f j) x
      have h3 : SchwartzMap.seminorm ℝ 0 0 (f j) ≤
          ∑ j' : Fin d, SchwartzMap.seminorm ℝ 0 0 (f j') :=
        Finset.single_le_sum (fun j' _ => apply_nonneg _ _) (Finset.mem_univ j)
      have htri := abs_sub_le (g j x) (f j x) 0
      simp only [sub_zero] at htri
      have hδ1 : δ ≤ 1 := min_le_left _ _
      dsimp [B]; linarith
    obtain ⟨i₀, hi₀⟩ := henum_surj ⟨d, fun j => (M, p_fn j)⟩
    have hmon_eq_lat : ∀ m φ,
        evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) (monP i₀) φ =
        ∏ j : Fin d, latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (g j) φ := fun m φ => by
      change evalLatPoly (n_seq m) (dyadicHalf (k_seq m))
        (monomialPoly (enumMon i₀).1 (fun j => denseTest ((enumMon i₀).2 j).1 ((enumMon i₀).2 j).2)) φ = _
      rw [hi₀, monomialPoly_evalLat]
    have hmon_eq_cont : ∀ ξ : TemperedField,
        (monP i₀).eval ξ = ∏ j : Fin d, ξ (g j) := fun ξ => by
      change (monomialPoly (enumMon i₀).1 (fun j => denseTest ((enumMon i₀).2 j).1 ((enumMon i₀).2 j).2)).eval ξ = _
      rw [hi₀, monomialPoly_eval]
    have hg_tend : Tendsto
        (fun m => ∫ φ, ∏ j : Fin d, latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (g j) φ
          ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))))
        atTop (𝓝 (∫ ξ, ∏ j : Fin d, ξ (g j) ∂S.criticalLaw.toMeasure)) := by
      simpa only [hmon_eq_lat, hmon_eq_cont] using hmon_tend i₀
    obtain ⟨m_mid, hm_mid⟩ := Metric.tendsto_atTop.mp hg_tend (ε / 3) (by positivity)
    -- Critical law approximation error ≤ L_const * δ < ε / 3
    have herr_crit : |(∫ ξ, ∏ j : Fin d, ξ (f j) ∂S.criticalLaw.toMeasure) -
        (∫ ξ, ∏ j : Fin d, ξ (g j) ∂S.criticalLaw.toMeasure)| ≤ L_const * δ := by
      refine abs_integral_prod_sub_prod_le (μ := S.criticalLaw.toMeasure)
        (a := fun j ξ => ξ (f j)) (b := fun j ξ => ξ (g j)) hC₂ hCd hδ.le
        (fun j => (continuous_eval_const (f j)).aestronglyMeasurable)
        (fun j => (continuous_eval_const (g j)).aestronglyMeasurable)
        (fun r => by
          have h := (criticalLaw_smear_L2p_bound S hZ hH hG hR hδ.le 1 (f r - g r)
            ((hf_comp r).sub (denseTest_hasCompactSupport M (p_fn r)))
            ((tsupport_sub _ _).trans (Set.union_subset (hf_R r) (denseTest_tsupport_subset M (p_fn r))))
            (fun x => by
              change |f r x - g r x| ≤ δ; rw [abs_sub_comm]; exact (hp_fn r x).le)).1
          simpa [map_sub] using h)
        (fun r => by
          have h := (criticalLaw_smear_L2p_bound S hZ hH hG hR hδ.le 1 (f r - g r)
            ((hf_comp r).sub (denseTest_hasCompactSupport M (p_fn r)))
            ((tsupport_sub _ _).trans (Set.union_subset (hf_R r) (denseTest_tsupport_subset M (p_fn r))))
            (fun x => by
              change |f r x - g r x| ≤ δ; rw [abs_sub_comm]; exact (hp_fn r x).le)).2
          have heq : (2 : ℝ) ^ (2 * 1 + 1) * (Nat.doubleFactorial (2 * 1 - 1) : ℝ) * (δ ^ 2 * K_R) ^ 1 =
              C₂ * δ ^ 2 := by dsimp [C₂, K_R]; ring
          have h' : ∫ ξ : TemperedField, (ξ (f r) - ξ (g r)) ^ 2 ∂S.criticalLaw.toMeasure ≤
              (2 : ℝ) ^ (2 * 1 + 1) * (Nat.doubleFactorial (2 * 1 - 1) : ℝ) * (δ ^ 2 * K_R) ^ 1 := by
            simpa only [map_sub, mul_one] using h
          exact h'.trans_eq heq)
        (fun j => (criticalLaw_smear_L2p_bound S hZ hH hG hR hB_pos.le d (f j)
          (hf_comp j) (hf_R j) (hf_B j)).1)
        (fun j => (criticalLaw_smear_L2p_bound S hZ hH hG hR hB_pos.le d (g j)
          (denseTest_hasCompactSupport M (p_fn j)) (denseTest_tsupport_subset M (p_fn j)) (hg_B j)).1)
        (fun j => (criticalLaw_smear_L2p_bound S hZ hH hG hR hB_pos.le d (f j)
          (hf_comp j) (hf_R j) (hf_B j)).2)
        (fun j => (criticalLaw_smear_L2p_bound S hZ hH hG hR hB_pos.le d (g j)
          (denseTest_hasCompactSupport M (p_fn j)) (denseTest_tsupport_subset M (p_fn j)) (hg_B j)).2)
    refine ⟨max m_R m_mid, fun m hm => ?_⟩
    have hmR : m_R ≤ m := le_trans (le_max_left _ _) hm
    have hmm : m_mid ≤ m := le_trans (le_max_right _ _) hm
    set μ_m := latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))
    haveI : IsProbabilityMeasure μ_m :=
      LatticeBasics.latticeGibbsMeasure_isProbabilityMeasure _ _ S.lam _ S.hlam
    have hsmear_meas : ∀ (g : RealTest),
        Measurable (latticeSmear (n_seq m) (dyadicHalf (k_seq m)) g) := fun g => by
      unfold latticeSmear
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun u _ =>
        measurable_const.mul (measurable_pi_apply u))
    have herr_lat : |(∫ φ, ∏ j : Fin d, latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (f j) φ ∂μ_m) -
        (∫ φ, ∏ j : Fin d, latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (g j) φ ∂μ_m)| ≤
        L_const * δ := by
      refine abs_integral_prod_sub_prod_le (μ := μ_m)
        (a := fun j φ => latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (f j) φ)
        (b := fun j φ => latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (g j) φ)
        hC₂ hCd hδ.le
        (fun j => (hsmear_meas (f j)).aestronglyMeasurable)
        (fun j => (hsmear_meas (g j)).aestronglyMeasurable)
        (fun r => by
          have hp := LatticeBasics.latticeGibbsMeasure_integrable_smear_prod (n_seq m)
            (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m)) S.hlam (m := 2)
            (fun _ u => f r (sitePos _ _ u) - g r (sitePos _ _ u))
          refine hp.congr (Eventually.of_forall fun φ => ?_)
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hbase : (mesh (n_seq m)) ^ 3 * ∑ u : LatSite (n_seq m) (dyadicHalf (k_seq m)),
              (f r (sitePos (n_seq m) (dyadicHalf (k_seq m)) u) -
                g r (sitePos (n_seq m) (dyadicHalf (k_seq m)) u)) * φ u =
              latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (f r) φ -
                latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (g r) φ := by
            unfold latticeSmear
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; refine Finset.sum_congr rfl fun u _ => by ring
          rw [hbase])
        (fun r => by
          have h := lattice_smear_L2p_bound_signed hZ hH (hn_spec m).1 hR hδ.le (hm_R m hmR)
            (hn_spec m).2.1 (hn_spec m).2.2.1 1
            (fun u => f r (sitePos _ _ u) - g r (sitePos _ _ u))
            (fun u => by rw [abs_sub_comm]; exact (hp_fn r _).le)
            (fun u hu => by
              have hne : (f r - g r) (sitePos _ _ u) ≠ 0 := hu
              exact ((tsupport_sub _ _).trans
                (Set.union_subset (hf_R r) (denseTest_tsupport_subset M (p_fn r))))
                (subset_tsupport _ hne))
          have hrewrite : (fun φ => (latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (f r) φ -
              latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (g r) φ) ^ 2) =
              fun φ => ((mesh (n_seq m)) ^ 3 * ∑ u, (f r (sitePos _ _ u) - g r (sitePos _ _ u)) * φ u) ^ (2 * 1) := by
            funext φ; unfold latticeSmear; rw [mul_one, ← mul_sub, ← Finset.sum_sub_distrib]
            congr 2; refine Finset.sum_congr rfl fun u _ => by ring
          rw [hrewrite]
          refine h.trans_eq ?_
          dsimp [C₂, K_R]; ring)
        (fun j => by
          have hp := LatticeBasics.latticeGibbsMeasure_integrable_smear_prod (n_seq m)
            (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m)) S.hlam (m := 2 * d)
            (fun _ u => f j (sitePos _ _ u))
          refine hp.congr (Eventually.of_forall fun φ => ?_)
          simp [latticeSmear, Finset.prod_const])
        (fun j => by
          have hp := LatticeBasics.latticeGibbsMeasure_integrable_smear_prod (n_seq m)
            (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m)) S.hlam (m := 2 * d)
            (fun _ u => g j (sitePos _ _ u))
          refine hp.congr (Eventually.of_forall fun φ => ?_)
          simp [latticeSmear, Finset.prod_const])
        (fun j => lattice_smear_L2p_bound_signed hZ hH (hn_spec m).1 hR hB_pos.le (hm_R m hmR)
          (hn_spec m).2.1 (hn_spec m).2.2.1 d (fun u => f j (sitePos _ _ u))
          (fun u => hf_B j _) (fun u hu => hf_R j (subset_tsupport _ hu)))
        (fun j => lattice_smear_L2p_bound_signed hZ hH (hn_spec m).1 hR hB_pos.le (hm_R m hmR)
          (hn_spec m).2.1 (hn_spec m).2.2.1 d (fun u => g j (sitePos _ _ u))
          (fun u => hg_B j _) (fun u hu => denseTest_tsupport_subset M (p_fn j) (subset_tsupport _ hu)))
    have hmid : |(∫ φ, ∏ j : Fin d, latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (g j) φ ∂μ_m) -
        (∫ ξ, ∏ j : Fin d, ξ (g j) ∂S.criticalLaw.toMeasure)| < ε / 3 := by
      simpa [Real.dist_eq, μ_m] using hm_mid m hmm
    rw [Real.dist_eq]
    have htri1 := abs_sub_le
      (∫ φ, ∏ j : Fin d, latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (f j) φ ∂μ_m)
      (∫ φ, ∏ j : Fin d, latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (g j) φ ∂μ_m)
      (∫ ξ, ∏ j : Fin d, ξ (f j) ∂S.criticalLaw.toMeasure)
    have htri2 := abs_sub_le
      (∫ φ, ∏ j : Fin d, latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (g j) φ ∂μ_m)
      (∫ ξ, ∏ j : Fin d, ξ (g j) ∂S.criticalLaw.toMeasure)
      (∫ ξ, ∏ j : Fin d, ξ (f j) ∂S.criticalLaw.toMeasure)
    rw [abs_sub_comm (∫ ξ, ∏ j : Fin d, ξ (g j) ∂S.criticalLaw.toMeasure)] at htri2
    linarith
  -- Step 4: extend from monomials to any FieldPoly by linearity
  refine ⟨k_seq, n_seq, hk_mono, hn_mono, fun m => (hn_spec m).1,
    fun m => ⟨(hn_spec m).2.1, (hn_spec m).2.2.1⟩, fun P hP_comp => ?_⟩
  have hlat_eq : ∀ m,
      ∫ φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) P φ
        ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))) =
      ∑ t : Fin P.terms, P.coeff t *
        ∫ φ, ∏ j : Fin (P.deg t), latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (P.tests t j) φ
          ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))) := by
    intro m
    unfold evalLatPoly
    rw [integral_sum']
    · refine Finset.sum_congr rfl fun t _ => integral_const_mul _ _
    · intro t _
      exact (LatticeBasics.latticeGibbsMeasure_integrable_smear_prod _ _ S.lam _ S.hlam
        (m := P.deg t) (fun j u => P.tests t j (sitePos _ _ u))).const_mul (P.coeff t)
  have hcrit_eq :
      ∫ ξ, P.eval ξ ∂S.criticalLaw.toMeasure =
      ∑ t : Fin P.terms, P.coeff t *
        ∫ ξ, ∏ j : Fin (P.deg t), ξ (P.tests t j) ∂S.criticalLaw.toMeasure := by
    unfold FieldPoly.eval
    rw [integral_sum']
    · refine Finset.sum_congr rfl fun t _ => integral_const_mul _ _
    · intro t _
      have hex_R : ∃ R : ℝ, 1 ≤ R ∧ ∀ j : Fin (P.deg t), tsupport (P.tests t j : E3 → ℝ) ⊆ cube R := by
        have h1 : ∀ j : Fin (P.deg t), ∃ r : ℝ, tsupport (P.tests t j : E3 → ℝ) ⊆ cube r := fun j => by
          obtain ⟨r, hr⟩ := (hP_comp t j).isCompact.isBounded.subset_closedBall (0 : E3)
          exact ⟨r, hr.trans fun x hx => (Analysis3D.supNorm_le_norm x).trans
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)⟩
        choose r_fn hr_fn using h1
        have hsum_nn : 0 ≤ ∑ j : Fin (P.deg t), max (r_fn j) 0 :=
          Finset.sum_nonneg fun _ _ => le_max_right _ _
        refine ⟨1 + ∑ j : Fin (P.deg t), max (r_fn j) 0, by linarith,
          fun j => (hr_fn j).trans fun x hx => ?_⟩
        change supNorm x ≤ 1 + ∑ j' : Fin (P.deg t), max (r_fn j') 0
        change supNorm x ≤ r_fn j at hx
        have := Finset.single_le_sum (f := fun j' : Fin (P.deg t) => max (r_fn j') 0)
          (fun _ _ => le_max_right _ _) (Finset.mem_univ j)
        linarith [le_max_left (r_fn j) 0]
      obtain ⟨R, hR, hRsupp⟩ := hex_R
      obtain ⟨_, _, _, _, hmt_int, _, _, _⟩ :=
        poly_moment_transfer S hZ hH hG (monomialPoly (P.deg t) (P.tests t)) hR
          (fun _ j => ⟨hP_comp t j, hRsupp j⟩)
      have hInt : Integrable (fun ξ : TemperedField => ∏ j : Fin (P.deg t), ξ (P.tests t j))
          S.criticalLaw.toMeasure := by
        have hEq : (monomialPoly (P.deg t) (P.tests t)).eval =
            fun ξ : TemperedField => ∏ j : Fin (P.deg t), ξ (P.tests t j) :=
          funext (monomialPoly_eval _ _)
        simpa only [hEq] using hmt_int
      exact hInt.const_mul (P.coeff t)
  simp_rw [hlat_eq, hcrit_eq]
  have hsum_tend : ∀ (s : Finset (Fin P.terms)),
      Tendsto (fun m => ∑ t ∈ s, P.coeff t *
          ∫ φ, ∏ j : Fin (P.deg t), latticeSmear (n_seq m) (dyadicHalf (k_seq m)) (P.tests t j) φ
            ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))))
        atTop (𝓝 (∑ t ∈ s, P.coeff t *
          ∫ ξ, ∏ j : Fin (P.deg t), ξ (P.tests t j) ∂S.criticalLaw.toMeasure)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert t s ht ih =>
      simp_rw [Finset.sum_insert ht]
      exact ((hany_mon (P.deg t) (P.tests t) (fun j => hP_comp t j)).const_mul (P.coeff t)).add ih
  exact hsum_tend Finset.univ

/-- Stage B2: Simultaneous weak `L²` local limit `G : E3 → ℝ` along a subsequence of
`exists_universal_diag_seq`, giving `A_a(n_seq j) r → cubeAverage G r` and compact-support
covariance density representation. -/
private lemma exists_weak_L2_limit_G (S : Phi4Setup)
    (hZ : ZhaoInputs S) (hH : HuangInputs S) (hG : Goel287Inputs S) :
    ∃ (G : E3 → ℝ) (k_seq n_seq : ℕ → ℕ),
      StrictMono k_seq ∧
      StrictMono n_seq ∧
      (∀ j, 1 ≤ n_seq j) ∧
      (∀ M : ℕ, MemLp G 2 (volume.restrict (cube ((M : ℝ) + 1)))) ∧
      LocallyIntegrable G volume ∧
      (∀ M : ℕ, ∀ ψ : E3 → ℝ, MemLp ψ 2 (volume.restrict (cube ((M : ℝ) + 1))) →
        Tendsto (fun j => ∫ x in cube ((M : ℝ) + 1), S.G_a_cell (n_seq j) x * ψ x)
          atTop (𝓝 (∫ x in cube ((M : ℝ) + 1), G x * ψ x)) ∧
        Tendsto (fun j => ∫ x in cube ((M : ℝ) + 1), S.S_cell (n_seq j) (dyadicHalf (k_seq j)) x * ψ x)
          atTop (𝓝 (∫ x in cube ((M : ℝ) + 1), G x * ψ x))) ∧
      (∀ r : ℝ, 0 < r → Tendsto (fun j => S.A_a (n_seq j) r) atTop (𝓝 (cubeAverage G r))) ∧
      (∀ (P : FieldPoly), (∀ k j, HasCompactSupport (P.tests k j : E3 → ℝ)) →
        Tendsto
          (fun m => ∫ φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) P φ
            ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))))
          atTop (𝓝 (∫ ξ, P.eval ξ ∂S.criticalLaw.toMeasure))) ∧
      (∀ f h : RealTest, HasCompactSupport (f : E3 → ℝ) → HasCompactSupport (h : E3 → ℝ) →
        fieldCov S.criticalLaw f h = ∫ x : E3, ∫ y : E3, f x * h y * G (x - y)) := by
  obtain ⟨k₀, n₀, hk₀, hn₀, hn₀_pos, htorus₀, hdiag₀⟩ :=
    exists_universal_diag_seq S hZ hH hG
  -- Embed (cube (M+1)).indicator (G_a_cell (n₀ j)) into H = Lp ℝ 2 volume
  let H := Lp ℝ 2 (volume : Measure E3)
  have hu_mem : ∀ (M j : ℕ),
      MemLp ((cube ((M : ℝ) + 1)).indicator (S.G_a_cell (n₀ j))) 2 volume := fun M j =>
    (memLp_indicator_iff_restrict (Analysis3D.cube_measurableSet _).nullMeasurableSet).mpr
      (G_a_cell_memLp_cube S (n₀ j) _)
  let u (M j : ℕ) : H := (hu_mem M j).toLp _
  have hcZ := hZ.hc_Z; have hCZ := hZ.hC_Z
  let B_M (M : ℕ) : ℝ := Real.sqrt (hZ.C_Z * (hZ.C_Z / hZ.c_Z) ^ 2 * ((M : ℝ) + 1))
  have hBM_nn : ∀ M, 0 ≤ B_M M := fun _ => Real.sqrt_nonneg _
  have hu_norm : ∀ (M j : ℕ), ‖u M j‖ ≤ B_M M := fun M j => by
    have hsq : ‖u M j‖ ^ 2 ≤ hZ.C_Z * (hZ.C_Z / hZ.c_Z) ^ 2 * ((M : ℝ) + 1) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : ∫ x : E3, inner ℝ ((u M j : E3 → ℝ) x) ((u M j : E3 → ℝ) x) =
          ∫ x in cube ((M : ℝ) + 1), (S.G_a_cell (n₀ j) x) ^ 2 := by
        rw [← integral_indicator (Analysis3D.cube_measurableSet _)]
        refine integral_congr_ae ?_
        filter_upwards [(hu_mem M j).coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial]
        by_cases hxM : x ∈ cube ((M : ℝ) + 1)
        · simp [Set.indicator_of_mem hxM, sq]
        · simp [Set.indicator_of_notMem hxM]
      rw [hcongr]
      exact G_a_cell_L2_cube_bound hZ (hn₀_pos j) (by linarith [Nat.cast_nonneg (α := ℝ) M])
    exact Real.le_sqrt_of_sq_le hsq
  -- Simultaneous diagonal subsequence on dense sequence d : ℕ → H
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  have hcs_bdd : ∀ (code j : ℕ),
      |inner ℝ (u (Nat.unpair code).1 j) (d (Nat.unpair code).2)| ≤
        B_M (Nat.unpair code).1 * ‖d (Nat.unpair code).2‖ := fun code j =>
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hu_norm _ j) (norm_nonneg _))
  obtain ⟨φ, L_val, hφ_mono, hφ_tend⟩ :=
    Analysis3D.exists_subseq_forall_tendsto_of_bdd
      (a := fun code j => inner ℝ (u (Nat.unpair code).1 j) (d (Nat.unpair code).2))
      (fun code => mul_nonneg (hBM_nn _) (norm_nonneg _)) hcs_bdd
  -- For each M : ℕ, Riesz representation gives weak L² limit v M : H along φ
  have hex_v : ∀ M : ℕ, ∃ v : H, ∀ x : H,
      Tendsto (fun j => inner ℝ (u M (φ j)) x) atTop (𝓝 (inner ℝ v x)) := by
    intro M
    have hcauchy : ∀ x : H, CauchySeq (fun j => inner ℝ (u M (φ j)) x) := by
      intro x
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hδ : 0 < ε / (3 * (B_M M + 1)) := by have := hBM_nn M; positivity
      obtain ⟨y, ⟨r, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp (hd x) _ hδ
      have hr_tend : Tendsto (fun j => inner ℝ (u M (φ j)) (d r)) atTop
          (𝓝 (L_val (Nat.pair M r))) := by
        simpa [Nat.unpair_pair] using hφ_tend (Nat.pair M r)
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hr_tend.cauchySeq (ε / 3) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 : |inner ℝ (u M (φ m)) x - inner ℝ (u M (φ m)) (d r)| ≤ B_M M * ‖x - d r‖ := by
        rw [← inner_sub_right]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu_norm M _) (norm_nonneg _))
      have h2 : |inner ℝ (u M (φ n)) x - inner ℝ (u M (φ n)) (d r)| ≤ B_M M * ‖x - d r‖ := by
        rw [← inner_sub_right]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu_norm M _) (norm_nonneg _))
      have hdist : ‖x - d r‖ < ε / (3 * (B_M M + 1)) := by rwa [← dist_eq_norm]
      have hBdist : B_M M * ‖x - d r‖ < ε / 3 := by
        have hlt1 : B_M M * ‖x - d r‖ ≤ B_M M * (ε / (3 * (B_M M + 1))) :=
          mul_le_mul_of_nonneg_left hdist.le (hBM_nn M)
        have hlt2 : B_M M * (ε / (3 * (B_M M + 1))) < ε / 3 := by
          have : B_M M * (ε / (3 * (B_M M + 1))) = (B_M M / (B_M M + 1)) * (ε / 3) := by
            have := hBM_nn M; field_simp
          rw [this]
          have hfrac : B_M M / (B_M M + 1) < 1 :=
            (div_lt_one (by linarith [hBM_nn M])).mpr (by linarith)
          nlinarith
        exact lt_of_le_of_lt hlt1 hlt2
      have hmid : |inner ℝ (u M (φ m)) (d r) - inner ℝ (u M (φ n)) (d r)| < ε / 3 := by
        simpa [Real.dist_eq] using hN m hm n hn
      rw [Real.dist_eq]
      have htri1 := abs_sub_le (inner ℝ (u M (φ m)) x) (inner ℝ (u M (φ m)) (d r)) (inner ℝ (u M (φ n)) x)
      have htri2 := abs_sub_le (inner ℝ (u M (φ m)) (d r)) (inner ℝ (u M (φ n)) (d r)) (inner ℝ (u M (φ n)) x)
      rw [abs_sub_comm (inner ℝ (u M (φ n)) (d r))] at htri2
      linarith
    have hex_lim : ∀ x : H, ∃ l : ℝ, Tendsto (fun j => inner ℝ (u M (φ j)) x) atTop (𝓝 l) :=
      fun x => cauchySeq_tendsto_of_complete (hcauchy x)
    choose Λ_fn hΛ using hex_lim
    let Λ : H →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := Λ_fn
        map_add' := fun x y =>
          tendsto_nhds_unique (hΛ (x + y)) (by simpa [inner_add_right] using (hΛ x).add (hΛ y))
        map_smul' := fun c x =>
          tendsto_nhds_unique (hΛ (c • x)) (by simpa [inner_smul_right] using (hΛ x).const_mul c) }
      (B_M M) (fun x => by
        rw [Real.norm_eq_abs]
        refine le_of_tendsto (hΛ x).abs (Eventually.of_forall fun j => ?_)
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu_norm M _) (norm_nonneg _)))
    let v : H := (InnerProductSpace.toDual ℝ H).symm Λ
    refine ⟨v, fun x => ?_⟩
    have hv : inner ℝ v x = Λ_fn x := by simp [v, Λ]
    rw [hv]; exact hΛ x
  choose v hv_tend using hex_v
  -- Compatibility: for m ≤ M, v m =ᵐ v M on cube (m + 1)
  have hv_compat : ∀ {m M : ℕ}, m ≤ M →
      (v m : E3 → ℝ) =ᵐ[volume.restrict (cube ((m : ℝ) + 1))] (v M : E3 → ℝ) := by
    intro m M hmM
    have hdiff_mem : MemLp ((cube ((m : ℝ) + 1)).indicator
        (fun x => (v m : E3 → ℝ) x - (v M : E3 → ℝ) x)) 2 volume :=
      ((Lp.memLp (v m)).sub (Lp.memLp (v M))).indicator
        (Analysis3D.cube_measurableSet _).nullMeasurableSet
    let w : H := hdiff_mem.toLp _
    have hsame_j : ∀ j, inner ℝ (u m (φ j)) w = inner ℝ (u M (φ j)) w := fun j => by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hu_mem m (φ j)).coeFn_toLp, (hu_mem M (φ j)).coeFn_toLp,
        hdiff_mem.coeFn_toLp] with x hxm hxM hxw
      rw [hxm, hxM, hxw]
      by_cases hxm_in : x ∈ cube ((m : ℝ) + 1)
      · have hxM_in : x ∈ cube ((M : ℝ) + 1) := by
          change supNorm x ≤ (M : ℝ) + 1
          change supNorm x ≤ (m : ℝ) + 1 at hxm_in
          have : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hmM
          linarith
        simp [Set.indicator_of_mem hxm_in, Set.indicator_of_mem hxM_in]
      · simp [Set.indicator_of_notMem hxm_in]
    have hinner_eq : inner ℝ (v m) w = inner ℝ (v M) w :=
      tendsto_nhds_unique (hv_tend m w) (by simpa only [hsame_j] using hv_tend M w)
    have hzero : ∫ x in cube ((m : ℝ) + 1), ((v m : E3 → ℝ) x - (v M : E3 → ℝ) x) ^ 2 = 0 := by
      have h1 : inner ℝ (v m - v M) w = 0 := by rw [inner_sub_left, hinner_eq, sub_self]
      rw [L2.inner_def] at h1
      rw [← h1, ← integral_indicator (Analysis3D.cube_measurableSet _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (v m) (v M), hdiff_mem.coeFn_toLp] with x hsub hxw
      rw [hsub, hxw, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
      by_cases hxm_in : x ∈ cube ((m : ℝ) + 1)
      · simp [Set.indicator_of_mem hxm_in, sq]
      · simp [Set.indicator_of_notMem hxm_in]
    have hint_sq : IntegrableOn (fun x => ((v m : E3 → ℝ) x - (v M : E3 → ℝ) x) ^ 2)
        (cube ((m : ℝ) + 1)) volume := by
      have h2 := ((Lp.memLp (v m)).sub (Lp.memLp (v M))).integrable_sq
      exact h2.integrableOn
    have hae_sq : (fun x => ((v m : E3 → ℝ) x - (v M : E3 → ℝ) x) ^ 2) =ᵐ[volume.restrict (cube ((m : ℝ) + 1))] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hint_sq).mp hzero
    filter_upwards [hae_sq] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  -- Glue G globally by shells m = ⌊supNorm x⌋
  let G : E3 → ℝ := fun x => (v (Nat.floor (supNorm x)) : E3 → ℝ) x
  have hG_eq_v : ∀ M : ℕ, G =ᵐ[volume.restrict (cube ((M : ℝ) + 1))] (v (M + 1) : E3 → ℝ) := by
    intro M
    have hbad_null : ∀ m ∈ Finset.range (M + 1),
        volume ({x : E3 | x ∈ cube ((m : ℝ) + 1) ∧ (v m : E3 → ℝ) x ≠ (v (M + 1) : E3 → ℝ) x}) = 0 := by
      intro m hm
      have hmle : m ≤ M + 1 := Nat.le_of_lt_succ (Nat.lt_succ_of_lt (Finset.mem_range.mp hm))
      have hcompat := hv_compat hmle
      rw [Filter.EventuallyEq, ae_restrict_iff' (Analysis3D.cube_measurableSet _)] at hcompat
      have hnull := ae_iff.mp hcompat
      refine measure_mono_null (fun x hx => ?_) hnull
      simp [hx.1, hx.2]
    have hunion_null : volume (⋃ m ∈ Finset.range (M + 1),
        {x : E3 | x ∈ cube ((m : ℝ) + 1) ∧ (v m : E3 → ℝ) x ≠ (v (M + 1) : E3 → ℝ) x}) = 0 :=
      measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr hbad_null
    rw [Filter.EventuallyEq, ae_restrict_iff' (Analysis3D.cube_measurableSet _)]
    have hgood : ∀ᵐ x : E3 ∂volume, x ∉ ⋃ m ∈ Finset.range (M + 1),
        {x : E3 | x ∈ cube ((m : ℝ) + 1) ∧ (v m : E3 → ℝ) x ≠ (v (M + 1) : E3 → ℝ) x} :=
      compl_mem_ae_iff.mpr (by simpa using hunion_null)
    filter_upwards [hgood] with x hx hxM
    have hfloor_le : Nat.floor (supNorm x) ≤ M + 1 :=
      Nat.floor_le_of_le (by exact_mod_cast (show supNorm x ≤ ((M + 1 : ℕ) : ℝ) by push_cast; exact hxM))
    rcases eq_or_lt_of_le hfloor_le with heq | hlt
    · dsimp only [G]; rw [heq]
    · have hmem_range : Nat.floor (supNorm x) ∈ Finset.range (M + 1) := Finset.mem_range.mpr hlt
      have hx_in_m : x ∈ cube ((Nat.floor (supNorm x) : ℝ) + 1) := by
        change supNorm x ≤ (Nat.floor (supNorm x) : ℝ) + 1
        exact (Nat.lt_floor_add_one (supNorm x)).le
      by_contra hne
      exact hx (Set.mem_biUnion hmem_range ⟨hx_in_m, hne⟩)
  have hG_memLp : ∀ M : ℕ, MemLp G 2 (volume.restrict (cube ((M : ℝ) + 1))) := fun M =>
    ((Lp.memLp (v (M + 1))).restrict (cube ((M : ℝ) + 1))).ae_eq (hG_eq_v M).symm
  have hG_loc : LocallyIntegrable G volume := by
    intro x
    let M : ℕ := Nat.ceil (supNorm x + 1)
    have hsub : Metric.closedBall x 1 ⊆ cube ((M : ℝ) + 1) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      change supNorm y ≤ (M : ℝ) + 1
      have h1 : supNorm (y - x) ≤ 1 := (Analysis3D.supNorm_le_norm (y - x)).trans hy
      have hcoord : ∀ i : Fin 3, |y i| ≤ supNorm x + 1 := fun i => by
        have hx_i : |x i| ≤ supNorm x := by
          unfold supNorm; fin_cases i
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        have hyx_i : |y i - x i| ≤ 1 := by
          have : |(y - x) i| ≤ supNorm (y - x) := by
            unfold supNorm; fin_cases i
            · exact le_max_left _ _
            · exact le_trans (le_max_left _ _) (le_max_right _ _)
            · exact le_trans (le_max_right _ _) (le_max_right _ _)
          simpa [PiLp.sub_apply] using this.trans h1
        have htri := abs_sub_le (y i) (x i) 0
        simp only [sub_zero] at htri
        linarith
      have hsup_y : supNorm y ≤ supNorm x + 1 := max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))
      have hceil : supNorm x + 1 ≤ (M : ℝ) := Nat.le_ceil _
      linarith
    haveI := isFiniteMeasure_cube ((M : ℝ) + 1)
    exact ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one,
      ((hG_memLp M).integrable one_le_two).mono_measure (Measure.restrict_mono hsub le_rfl)⟩
  let k_seq : ℕ → ℕ := k₀ ∘ φ
  let n_seq : ℕ → ℕ := n₀ ∘ φ
  have hk_mono : StrictMono k_seq := hk₀.comp hφ_mono
  have hn_mono : StrictMono n_seq := hn₀.comp hφ_mono
  -- Weak L² convergence on every cube (M + 1) for both G_a_cell and S_cell
  have hweak_G : ∀ M : ℕ, ∀ ψ : E3 → ℝ, MemLp ψ 2 (volume.restrict (cube ((M : ℝ) + 1))) →
      Tendsto (fun j => ∫ x in cube ((M : ℝ) + 1), S.G_a_cell (n_seq j) x * ψ x)
        atTop (𝓝 (∫ x in cube ((M : ℝ) + 1), G x * ψ x)) ∧
      Tendsto (fun j => ∫ x in cube ((M : ℝ) + 1), S.S_cell (n_seq j) (dyadicHalf (k_seq j)) x * ψ x)
        atTop (𝓝 (∫ x in cube ((M : ℝ) + 1), G x * ψ x)) := by
    intro M ψ hψ
    have hψ_ind : MemLp ((cube ((M : ℝ) + 1)).indicator ψ) 2 volume :=
      (memLp_indicator_iff_restrict (Analysis3D.cube_measurableSet _).nullMeasurableSet).mpr hψ
    let w : H := hψ_ind.toLp _
    have h1 := hv_tend (M + 1) w
    have hlhs : ∀ j, inner ℝ (u (M + 1) (φ j)) w =
        ∫ x in cube ((M : ℝ) + 1), S.G_a_cell (n_seq j) x * ψ x := fun j => by
      rw [L2.inner_def, ← integral_indicator (Analysis3D.cube_measurableSet _)]
      refine integral_congr_ae ?_
      filter_upwards [(hu_mem (M + 1) (φ j)).coeFn_toLp, hψ_ind.coeFn_toLp] with x hxu hxw
      rw [hxu, hxw, RCLike.inner_apply, conj_trivial]
      by_cases hxM : x ∈ cube ((M : ℝ) + 1)
      · have hxM1 : x ∈ cube ((M : ℝ) + 1 + 1) := by
          change supNorm x ≤ (M : ℝ) + 1 + 1
          change supNorm x ≤ (M : ℝ) + 1 at hxM
          linarith
        have hcast : (((M + 1 : ℕ) : ℝ) + 1) = (M : ℝ) + 1 + 1 := by push_cast; ring
        rw [hcast, Set.indicator_of_mem hxM, Set.indicator_of_mem hxM, Set.indicator_of_mem hxM1]
        dsimp only [n_seq, Function.comp_apply]
        ring
      · simp [Set.indicator_of_notMem hxM]
    have hrhs : inner ℝ (v (M + 1)) w = ∫ x in cube ((M : ℝ) + 1), G x * ψ x := by
      rw [L2.inner_def, ← integral_indicator (Analysis3D.cube_measurableSet _)]
      have hcongr1 : ∫ x : E3, inner ℝ ((v (M + 1) : E3 → ℝ) x) ((w : E3 → ℝ) x) =
          ∫ x in cube ((M : ℝ) + 1), (v (M + 1) : E3 → ℝ) x * ψ x := by
        rw [← integral_indicator (Analysis3D.cube_measurableSet _)]
        refine integral_congr_ae ?_
        filter_upwards [hψ_ind.coeFn_toLp] with x hxw
        rw [hxw, RCLike.inner_apply, conj_trivial]
        by_cases hxM : x ∈ cube ((M : ℝ) + 1)
        · simp [Set.indicator_of_mem hxM, mul_comm]
        · simp [Set.indicator_of_notMem hxM]
      rw [hcongr1, integral_indicator (Analysis3D.cube_measurableSet _)]
      refine setIntegral_congr_ae (Analysis3D.cube_measurableSet _) ?_
      have hGv := hG_eq_v M
      rw [Filter.EventuallyEq, ae_restrict_iff' (Analysis3D.cube_measurableSet _)] at hGv
      filter_upwards [hGv] with x hx hxM
      rw [hx hxM]
    have hGa_tend : Tendsto (fun j => ∫ x in cube ((M : ℝ) + 1), S.G_a_cell (n_seq j) x * ψ x)
        atTop (𝓝 (∫ x in cube ((M : ℝ) + 1), G x * ψ x)) := by
      simpa only [hlhs, hrhs] using h1
    refine ⟨hGa_tend, ?_⟩
    -- S_cell - G_a_cell → 0 uniformly on cube (M + 1)
    have hdiff_zero : Tendsto (fun j =>
        (∫ x in cube ((M : ℝ) + 1), S.S_cell (n_seq j) (dyadicHalf (k_seq j)) x * ψ x) -
        (∫ x in cube ((M : ℝ) + 1), S.G_a_cell (n_seq j) x * ψ x)) atTop (𝓝 0) := by
      haveI := isFiniteMeasure_cube ((M : ℝ) + 1)
      have hψ_L1 : IntegrableOn (fun x => |ψ x|) (cube ((M : ℝ) + 1)) volume :=
        (hψ.integrable one_le_two).abs
      have hL_top : Tendsto (fun j => (evenSide (dyadicHalf (k_seq j)) : ℝ)) atTop atTop := by
        simp_rw [evenSide_dyadicHalf_real]
        exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          ((tendsto_add_atTop_nat 1).comp hk_mono.tendsto_atTop)
      have hinv_zero : Tendsto (fun j =>
          (hZ.C_Z ^ 2 / hZ.c_Z) * ((evenSide (dyadicHalf (k_seq j)) : ℝ))⁻¹ *
            ∫ x in cube ((M : ℝ) + 1), |ψ x|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j => ((evenSide (dyadicHalf (k_seq j)) : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hL_top
        simpa using (h1.const_mul (hZ.C_Z ^ 2 / hZ.c_Z)).mul_const (∫ x in cube ((M : ℝ) + 1), |ψ x|)
      refine squeeze_zero_norm' ?_ hinv_zero
      filter_upwards [hL_top.eventually_ge_atTop (10 * ((M : ℝ) + 1))] with j hjL
      have hM_L10 : (M : ℝ) + 1 ≤ (evenSide (dyadicHalf (k_seq j)) : ℝ) / 10 := by linarith
      have hL1 : (1 : ℝ) ≤ (evenSide (dyadicHalf (k_seq j)) : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) M]
      have hAL := (A_a_uniform_bounds hZ (hn₀_pos (φ j)) hL1).2.2
      have hSψ : IntegrableOn (fun x => S.S_cell (n_seq j) (dyadicHalf (k_seq j)) x * ψ x)
          (cube ((M : ℝ) + 1)) volume :=
        (S_cell_memLp_cube S (n_seq j) (dyadicHalf (k_seq j)) _).integrable_mul hψ
      have hGψ : IntegrableOn (fun x => S.G_a_cell (n_seq j) x * ψ x)
          (cube ((M : ℝ) + 1)) volume :=
        (G_a_cell_memLp_cube S (n_seq j) _).integrable_mul hψ
      rw [Real.norm_eq_abs, ← integral_sub hSψ hGψ]
      calc |∫ x in cube ((M : ℝ) + 1),
              (S.S_cell (n_seq j) (dyadicHalf (k_seq j)) x * ψ x - S.G_a_cell (n_seq j) x * ψ x)|
          ≤ ∫ x in cube ((M : ℝ) + 1),
              |S.S_cell (n_seq j) (dyadicHalf (k_seq j)) x * ψ x - S.G_a_cell (n_seq j) x * ψ x| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in cube ((M : ℝ) + 1),
              ((hZ.C_Z ^ 2 / hZ.c_Z) * ((evenSide (dyadicHalf (k_seq j)) : ℝ))⁻¹) * |ψ x| := by
            refine setIntegral_mono_on (hSψ.sub hGψ).abs (hψ_L1.const_mul _)
              (Analysis3D.cube_measurableSet _) fun x hx => ?_
            rw [← sub_mul, abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have htd := (htorus₀ (φ j)).2 x (le_trans hx hM_L10)
            calc |S.S_cell (n_seq j) (dyadicHalf (k_seq j)) x - S.G_a_cell (n_seq j) x|
                ≤ hZ.C_Z * S.A_a (n_seq j) (evenSide (dyadicHalf (k_seq j)) : ℝ) := htd
              _ ≤ hZ.C_Z * ((hZ.C_Z / hZ.c_Z) * ((evenSide (dyadicHalf (k_seq j)) : ℝ))⁻¹) :=
                  mul_le_mul_of_nonneg_left hAL hCZ.le
              _ = (hZ.C_Z ^ 2 / hZ.c_Z) * ((evenSide (dyadicHalf (k_seq j)) : ℝ))⁻¹ := by ring
        _ = (hZ.C_Z ^ 2 / hZ.c_Z) * ((evenSide (dyadicHalf (k_seq j)) : ℝ))⁻¹ *
              ∫ x in cube ((M : ℝ) + 1), |ψ x| := integral_const_mul _ _
    simpa only [zero_add, sub_add_cancel] using hdiff_zero.add hGa_tend
  -- Corollary 1: A_a (n_seq j) r → cubeAverage G r for every r > 0
  have hA_tend : ∀ r : ℝ, 0 < r → Tendsto (fun j => S.A_a (n_seq j) r) atTop (𝓝 (cubeAverage G r)) := by
    intro r hr
    let M : ℕ := Nat.ceil r
    have hrM : r ≤ (M : ℝ) + 1 := by linarith [Nat.le_ceil r]
    have hsub : cube r ⊆ cube ((M : ℝ) + 1) := fun x hx => le_trans hx hrM
    have hψ : MemLp ((cube r).indicator (fun _ : E3 => (1 : ℝ))) 2 (volume.restrict (cube ((M : ℝ) + 1))) := by
      haveI := isFiniteMeasure_cube ((M : ℝ) + 1)
      exact (memLp_const (1 : ℝ)).indicator (Analysis3D.cube_measurableSet r).nullMeasurableSet
    have h1 := (hweak_G M _ hψ).1.const_mul (r ^ (-3 : ℝ))
    have hcongr_j : ∀ j, r ^ (-3 : ℝ) * ∫ x in cube ((M : ℝ) + 1),
        S.G_a_cell (n_seq j) x * (cube r).indicator (fun _ => (1 : ℝ)) x = S.A_a (n_seq j) r := fun j => by
      unfold Phi4Data.A_a cubeAverage
      congr 1
      have hmul : (fun x => S.G_a_cell (n_seq j) x * (cube r).indicator (fun _ => (1 : ℝ)) x) =
          (cube r).indicator (S.G_a_cell (n_seq j)) := by
        funext x; by_cases hx : x ∈ cube r <;> simp [hx]
      rw [hmul, setIntegral_indicator (Analysis3D.cube_measurableSet r), Set.inter_eq_right.mpr hsub]
    have hcongr_lim : r ^ (-3 : ℝ) * ∫ x in cube ((M : ℝ) + 1),
        G x * (cube r).indicator (fun _ => (1 : ℝ)) x = cubeAverage G r := by
      unfold cubeAverage
      congr 1
      have hmul : (fun x => G x * (cube r).indicator (fun _ => (1 : ℝ)) x) = (cube r).indicator G := by
        funext x; by_cases hx : x ∈ cube r <;> simp [hx]
      rw [hmul, setIntegral_indicator (Analysis3D.cube_measurableSet r), Set.inter_eq_right.mpr hsub]
    simpa only [hcongr_j, hcongr_lim] using h1
  -- Corollary 2: hlattice_diag on (k_seq, n_seq)
  have hdiag : ∀ (P : FieldPoly), (∀ k j, HasCompactSupport (P.tests k j : E3 → ℝ)) →
      Tendsto
        (fun m => ∫ φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) P φ
          ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))))
        atTop (𝓝 (∫ ξ, P.eval ξ ∂S.criticalLaw.toMeasure)) := fun P hP =>
    (hdiag₀ P hP).comp hφ_mono.tendsto_atTop
  -- Corollary 3: compact-support RepresentsCovDensity
  have hrep_comp : ∀ f h : RealTest, HasCompactSupport (f : E3 → ℝ) → HasCompactSupport (h : E3 → ℝ) →
      fieldCov S.criticalLaw f h = ∫ x : E3, ∫ y : E3, f x * h y * G (x - y) := by
    intro f h hf hh
    -- Mean zero on compactly supported tests
    have hmean0 : ∀ g : RealTest, HasCompactSupport (g : E3 → ℝ) → fieldMean S.criticalLaw g = 0 := by
      intro g hg
      let P1 : FieldPoly := monomialPoly 1 (fun _ => g)
      have ht := hdiag P1 (fun _ _ => hg)
      have hzero : ∀ m, ∫ φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) P1 φ
          ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))) = 0 := fun m => by
        have h1 : ∀ φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) P1 φ =
            latticeSmear (n_seq m) (dyadicHalf (k_seq m)) g φ := fun φ => by
          rw [monomialPoly_evalLat]; simp
        simp_rw [h1]
        exact LatticeBasics.latticeGibbsMeasure_mean_zero _ _ S.lam _ S.hlam _
      simp_rw [hzero] at ht
      have hlim0 : ∫ ξ, P1.eval ξ ∂S.criticalLaw.toMeasure = 0 :=
        tendsto_nhds_unique ht tendsto_const_nhds
      have hP1 : ∀ ξ : TemperedField, P1.eval ξ = ξ g := fun ξ => by
        rw [monomialPoly_eval, Fin.prod_univ_one]
      unfold fieldMean
      simpa only [hP1] using hlim0
    have hcov_eq : fieldCov S.criticalLaw f h = ∫ ξ, ξ f * ξ h ∂S.criticalLaw.toMeasure := by
      unfold fieldCov; rw [hmean0 f hf, hmean0 h hh]; simp
    -- Pass lattice covariance to ∫ z in cube (2R + 2), (∫ x, f x * h (x - z)) * G z
    obtain ⟨rf, hrf⟩ := hf.isCompact.isBounded.subset_closedBall (0 : E3)
    obtain ⟨rh, hrh⟩ := hh.isCompact.isBounded.subset_closedBall (0 : E3)
    let M₀ : ℕ := Nat.ceil (max (max rf rh) 1)
    let R : ℝ := (M₀ : ℝ)
    have hR : 1 ≤ R := le_trans (le_max_right _ _) (Nat.le_ceil _)
    have hfR : tsupport (f : E3 → ℝ) ⊆ cube R := hrf.trans fun x hx => by
      change supNorm x ≤ R
      have h1 : ‖x‖ ≤ rf := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have h2 := Analysis3D.supNorm_le_norm x
      have h3 : max (max rf rh) 1 ≤ R := Nat.le_ceil _
      linarith [le_max_left rf rh, le_max_left (max rf rh) 1]
    have hhR : tsupport (h : E3 → ℝ) ⊆ cube R := hrh.trans fun x hx => by
      change supNorm x ≤ R
      have h1 : ‖x‖ ≤ rh := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have h2 := Analysis3D.supNorm_le_norm x
      have h3 : max (max rf rh) 1 ≤ R := Nat.le_ceil _
      linarith [le_max_right rf rh, le_max_left (max rf rh) 1]
    let P2 : FieldPoly := monomialPoly 2 (fun i => if i = 0 then f else h)
    have hP2_lat : ∀ m φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) P2 φ =
        latticeSmear (n_seq m) (dyadicHalf (k_seq m)) f φ *
        latticeSmear (n_seq m) (dyadicHalf (k_seq m)) h φ := fun m φ => by
      rw [monomialPoly_evalLat, Fin.prod_univ_two]; simp
    have hP2_cont : ∀ ξ, P2.eval ξ = ξ f * ξ h := fun ξ => by
      rw [monomialPoly_eval, Fin.prod_univ_two]; simp
    have hcov_tend : Tendsto (fun m =>
        ∫ φ, latticeSmear (n_seq m) (dyadicHalf (k_seq m)) f φ *
          latticeSmear (n_seq m) (dyadicHalf (k_seq m)) h φ
          ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))))
        atTop (𝓝 (fieldCov S.criticalLaw f h)) := by
      rw [hcov_eq]
      have ht := hdiag P2 (fun _ j => by fin_cases j <;> assumption)
      simpa only [hP2_lat, hP2_cont] using ht
    -- Weak L² limit of ∫ z in cube (2R + 2), F_cont z * S_cell z
    let F_cont (z : E3) : ℝ := ∫ x : E3, f x * h (x - z)
    have hFcont_cont : Continuous F_cont := by
      refine continuous_of_dominated (bound := fun x => |f x| * SchwartzMap.seminorm ℝ 0 0 h) ?_ ?_ ?_ ?_
      · intro z
        exact (f.continuous.mul (h.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
      · intro z
        exact Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (realTest_abs_le h _) (abs_nonneg _)
      · exact (f.integrable (μ := volume)).abs.mul_const _
      · exact Eventually.of_forall fun x =>
          continuous_const.mul (h.continuous.comp (continuous_const.sub continuous_id))
    let M2 : ℕ := 2 * M₀ + 1
    have hM2_eq : (M2 : ℝ) + 1 = 2 * R + 2 := by dsimp [M2, R]; push_cast; ring
    have hFcont_memLp : MemLp F_cont 2 (volume.restrict (cube ((M2 : ℝ) + 1))) := by
      haveI := isFiniteMeasure_cube ((M2 : ℝ) + 1)
      obtain ⟨MF, hMF⟩ := (Analysis3D.cube_isCompact _).exists_bound_of_continuousOn hFcont_cont.continuousOn
      refine MemLp.of_bound hFcont_cont.aestronglyMeasurable MF ?_
      filter_upwards [ae_restrict_mem (Analysis3D.cube_measurableSet _)] with z hz
      exact hMF z hz
    have hS_tend : Tendsto (fun m =>
        ∫ z in cube (2 * R + 2), F_cont z * S.S_cell (n_seq m) (dyadicHalf (k_seq m)) z)
        atTop (𝓝 (∫ z in cube (2 * R + 2), F_cont z * G z)) := by
      have h1 := (hweak_G M2 F_cont hFcont_memLp).2
      rw [hM2_eq] at h1
      simpa only [mul_comm (F_cont _)] using h1
    -- Difference → 0 by lattice_cov_riemann_approx
    obtain ⟨C_fh, hCfh_nn, hriem⟩ := lattice_cov_riemann_approx S f h hR hfR hhR
    have hL_top : Tendsto (fun m => (evenSide (dyadicHalf (k_seq m)) : ℝ)) atTop atTop := by
      simp_rw [evenSide_dyadicHalf_real]
      exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        ((tendsto_add_atTop_nat 1).comp hk_mono.tendsto_atTop)
    let S_bdd : ℝ := (hZ.C_Z / hZ.c_Z) * (2 * R + 2) ^ 2 + (2 * (2 * R + 2)) ^ 3 * (hZ.C_Z ^ 2 / hZ.c_Z)
    have hriem_zero : Tendsto (fun m =>
        (∫ φ, latticeSmear (n_seq m) (dyadicHalf (k_seq m)) f φ *
          latticeSmear (n_seq m) (dyadicHalf (k_seq m)) h φ
          ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m)))) -
        (∫ z in cube (2 * R + 2), F_cont z * S.S_cell (n_seq m) (dyadicHalf (k_seq m)) z))
        atTop (𝓝 0) := by
      have hbound_tend : Tendsto (fun m => C_fh * mesh (n_seq m) * S_bdd) atTop (𝓝 0) := by
        have hm0 : Tendsto (fun m => mesh (n_seq m)) atTop (𝓝 0) :=
          mesh_tendsto_zero.comp hn_mono.tendsto_atTop
        simpa using (hm0.const_mul C_fh).mul_const S_bdd
      refine squeeze_zero_norm' ?_ hbound_tend
      filter_upwards [hL_top.eventually_ge_atTop (10 * (2 * R + 2))] with m hmL
      have hRL : 2 * R + 2 ≤ (evenSide (dyadicHalf (k_seq m)) : ℝ) / 10 := by linarith
      rw [Real.norm_eq_abs]
      have h1 := hriem (n_seq m) (dyadicHalf (k_seq m)) (hn₀_pos (φ m)) hRL (htorus₀ (φ m)).1
      have h2 := S_cell_cube_integral_bound hZ (hn₀_pos (φ m)) (by linarith : 1 ≤ 2 * R + 2)
        hRL (htorus₀ (φ m)).2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hCfh_nn (LatticeBasics.mesh_pos _).le))
    have hcov_int : fieldCov S.criticalLaw f h = ∫ z in cube (2 * R + 2), F_cont z * G z :=
      tendsto_nhds_unique hcov_tend (by simpa only [zero_add, sub_add_cancel] using hriem_zero.add hS_tend)
    rw [hcov_int]
    -- Rewrite ∫ z in cube (2R + 2), (∫ x, f x * h (x - z)) * G z = ∫ x, ∫ y, f x * h y * G (x - y)
    have hFcont_zero : ∀ z : E3, z ∉ cube (2 * R + 2) → F_cont z = 0 := by
      intro z hz
      dsimp only [F_cont]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      by_contra hne
      have hxR : supNorm x ≤ R := hfR (subset_tsupport _ (left_ne_zero_of_mul hne))
      have hxzR : supNorm (x - z) ≤ R := hhR (subset_tsupport _ (right_ne_zero_of_mul hne))
      apply hz
      have hcoord : ∀ i : Fin 3, |z i| ≤ 2 * R + 2 := fun i => by
        have h1 : |x i| ≤ R := le_trans (by unfold supNorm; fin_cases i <;> simp [le_max_left, le_max_right]) hxR
        have h2 : |x i - z i| ≤ R := by
          have : |(x - z) i| ≤ supNorm (x - z) := by
            unfold supNorm; fin_cases i
            · exact le_max_left _ _
            · exact le_trans (le_max_left _ _) (le_max_right _ _)
            · exact le_trans (le_max_right _ _) (le_max_right _ _)
          simpa [PiLp.sub_apply] using this.trans hxzR
        have htri := abs_sub (x i) (x i - z i)
        rw [sub_sub_cancel] at htri
        linarith
      exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))
    have hset_eq : ∫ z in cube (2 * R + 2), F_cont z * G z = ∫ z : E3, F_cont z * G z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hFcont_zero z hz, zero_mul]
    rw [hset_eq]
    -- Product integrability of (x, z) ↦ f x * h (x - z) * G z
    have hprod_int : Integrable (fun p : E3 × E3 => f p.1 * h (p.1 - p.2) * G p.2)
        (volume.prod volume) := by
      have hG_meas : AEStronglyMeasurable (fun p : E3 × E3 => G p.2) (volume.prod volume) :=
        hG_loc.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => f p.1 * h (p.1 - p.2) * G p.2)
          (volume.prod volume) :=
        (((f.continuous.comp continuous_fst).mul
          (h.continuous.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable).mul hG_meas
      refine ⟨hmeas, ?_⟩
      unfold HasFiniteIntegral
      let Mh := SchwartzMap.seminorm ℝ 0 0 h
      have hdom : ∀ p : E3 × E3, ‖f p.1 * h (p.1 - p.2) * G p.2‖ₑ ≤
          ‖f p.1‖ₑ * (cube (2 * R + 2)).indicator (fun z => ENNReal.ofReal Mh * ‖G z‖ₑ) p.2 := by
        intro p
        by_cases hp : p.2 ∈ cube (2 * R + 2)
        · rw [Set.indicator_of_mem hp]
          simp only [eNorm_mul]
          calc ‖f p.1‖ₑ * ‖h (p.1 - p.2)‖ₑ * ‖G p.2‖ₑ
              ≤ ‖f p.1‖ₑ * ENNReal.ofReal Mh * ‖G p.2‖ₑ := by
                gcongr
                rw [Real.eNorm_eq_ofReal_abs]
                exact ENNReal.ofReal_le_ofReal (realTest_abs_le h _)
            _ = ‖f p.1‖ₑ * (ENNReal.ofReal Mh * ‖G p.2‖ₑ) := by ring
        · by_cases hne : f p.1 * h (p.1 - p.2) = 0
          · simp [hne]
          · exfalso
            have hxR : supNorm p.1 ≤ R := hfR (subset_tsupport _ (left_ne_zero_of_mul hne))
            have hxzR : supNorm (p.1 - p.2) ≤ R := hhR (subset_tsupport _ (right_ne_zero_of_mul hne))
            apply hp
            have hcoord : ∀ i : Fin 3, |p.2 i| ≤ 2 * R + 2 := fun i => by
              have h1 : |p.1 i| ≤ R := le_trans (by unfold supNorm; fin_cases i <;> simp [le_max_left, le_max_right]) hxR
              have h2 : |p.1 i - p.2 i| ≤ R := by
                have : |(p.1 - p.2) i| ≤ supNorm (p.1 - p.2) := by
                  unfold supNorm; fin_cases i
                  · exact le_max_left _ _
                  · exact le_trans (le_max_left _ _) (le_max_right _ _)
                  · exact le_trans (le_max_right _ _) (le_max_right _ _)
                simpa [PiLp.sub_apply] using this.trans hxzR
              have htri := abs_sub (p.1 i) (p.1 i - p.2 i)
              rw [sub_sub_cancel] at htri; linarith
            exact max_le (hcoord 0) (max_le (hcoord 1) (hcoord 2))
      calc ∫⁻ p : E3 × E3, ‖f p.1 * h (p.1 - p.2) * G p.2‖ₑ ∂(volume.prod volume)
          ≤ ∫⁻ p : E3 × E3, ‖f p.1‖ₑ *
              (cube (2 * R + 2)).indicator (fun z => ENNReal.ofReal Mh * ‖G z‖ₑ) p.2
              ∂(volume.prod volume) := lintegral_mono hdom
        _ = (∫⁻ x : E3, ‖f x‖ₑ) *
            (∫⁻ z : E3, (cube (2 * R + 2)).indicator (fun z => ENNReal.ofReal Mh * ‖G z‖ₑ) z) :=
            lintegral_prod_mul (f.continuous.aestronglyMeasurable.eNorm)
              ((aemeasurable_const.mul hG_loc.aestronglyMeasurable.eNorm).indicator
                (Analysis3D.cube_measurableSet _))
        _ < ⊤ := by
            refine ENNReal.mul_lt_top (f.integrable (μ := volume)).2 ?_
            rw [lintegral_indicator (Analysis3D.cube_measurableSet _),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (hG_loc.integrableOn_isCompact (Analysis3D.cube_isCompact _)).2
    have hmul_pull : (∫ z : E3, F_cont z * G z) = ∫ z : E3, ∫ x : E3, f x * h (x - z) * G z := by
      congr 1; ext z; dsimp [F_cont]; rw [← integral_mul_const]
    rw [hmul_pull, ← integral_integral_swap hprod_int]
    congr 1; ext x
    rw [← integral_sub_left_eq_self (fun y => f x * h y * G (x - y)) volume x]
    simp only [sub_sub_cancel]
  exact ⟨G, k_seq, n_seq, hk_mono, hn_mono, fun j => hn₀_pos (φ j),
    hG_memLp, hG_loc, hweak_G, hA_tend, hdiag, hrep_comp⟩

/-! ### Block 4: Stage C — Quantitative bounds on `G`, `A`, `V`, and upper power `3/2 - ξ` -/

/-- Helper: passing constant-on-`E` lower/upper bounds from a weakly `L²`-convergent sequence
`G_a_cell (n_seq j) ⇀ G` to a.e. bounds on `G` over `E ⊆ cube (M + 1)`. -/
private lemma ae_bounds_of_weak_L2
    {S : Phi4Setup} {G : E3 → ℝ} {n_seq : ℕ → ℕ}
    (hG_memLp : ∀ M : ℕ, MemLp G 2 (volume.restrict (cube ((M : ℝ) + 1))))
    (hweak_Ga : ∀ M : ℕ, ∀ ψ : E3 → ℝ, MemLp ψ 2 (volume.restrict (cube ((M : ℝ) + 1))) →
      Tendsto (fun j => ∫ x in cube ((M : ℝ) + 1), S.G_a_cell (n_seq j) x * ψ x)
        atTop (𝓝 (∫ x in cube ((M : ℝ) + 1), G x * ψ x)))
    {M : ℕ} {E : Set E3} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ cube ((M : ℝ) + 1))
    {L_seq U_seq : ℕ → ℝ} {L U : ℝ}
    (hL_tend : Tendsto L_seq atTop (𝓝 L)) (hU_tend : Tendsto U_seq atTop (𝓝 U))
    (hbound : ∀ᶠ j in atTop, ∀ x ∈ E, L_seq j ≤ S.G_a_cell (n_seq j) x ∧ S.G_a_cell (n_seq j) x ≤ U_seq j) :
    ∀ᵐ x : E3 ∂volume, x ∈ E → L ≤ G x ∧ G x ≤ U := by
  haveI := isFiniteMeasure_cube ((M : ℝ) + 1)
  -- For any measurable subset B ⊆ E, L * vol(B) ≤ ∫_B G ≤ U * vol(B)
  have hB_bounds : ∀ B : Set E3, MeasurableSet B → B ⊆ E →
      L * (volume B).toReal ≤ ∫ x in B, G x ∧ ∫ x in B, G x ≤ U * (volume B).toReal := by
    intro B hB_meas hB_sub
    have hB_cube : B ⊆ cube ((M : ℝ) + 1) := hB_sub.trans hE_sub
    have hB_fin : volume B ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono hB_cube)
        (by rw [Analysis3D.cube_volume (by positivity)]; exact ENNReal.ofReal_lt_top))
    have hψ : MemLp (B.indicator (fun _ : E3 => (1 : ℝ))) 2 (volume.restrict (cube ((M : ℝ) + 1))) :=
      (memLp_const (1 : ℝ)).indicator hB_meas.nullMeasurableSet
    have ht := hweak_Ga M _ hψ
    have hlhs : ∀ j, ∫ x in cube ((M : ℝ) + 1),
        S.G_a_cell (n_seq j) x * B.indicator (fun _ => (1 : ℝ)) x = ∫ x in B, S.G_a_cell (n_seq j) x := fun j => by
      have hmul : (fun x => S.G_a_cell (n_seq j) x * B.indicator (fun _ => (1 : ℝ)) x) =
          B.indicator (S.G_a_cell (n_seq j)) := by funext x; by_cases hx : x ∈ B <;> simp [hx]
      rw [hmul, setIntegral_indicator hB_meas, Set.inter_eq_right.mpr hB_cube]
    have hrhs : ∫ x in cube ((M : ℝ) + 1), G x * B.indicator (fun _ => (1 : ℝ)) x = ∫ x in B, G x := by
      have hmul : (fun x => G x * B.indicator (fun _ => (1 : ℝ)) x) = B.indicator G := by
        funext x; by_cases hx : x ∈ B <;> simp [hx]
      rw [hmul, setIntegral_indicator hB_meas, Set.inter_eq_right.mpr hB_cube]
    simp_rw [hlhs, hrhs] at ht
    constructor
    · refine le_of_tendsto_of_tendsto (hL_tend.mul_const (volume B).toReal) ht ?_
      filter_upwards [hbound] with j hj
      have hGint : IntegrableOn (S.G_a_cell (n_seq j)) B volume :=
        ((G_a_cell_memLp_cube S (n_seq j) _).integrable one_le_two).mono_measure
          (Measure.restrict_mono hB_cube le_rfl)
      have hconst : ∫ _x in B, L_seq j = L_seq j * (volume B).toReal := by
        rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const hB_fin) hGint hB_meas
        fun x hx => (hj x (hB_sub hx)).1
    · refine le_of_tendsto_of_tendsto ht (hU_tend.mul_const (volume B).toReal) ?_
      filter_upwards [hbound] with j hj
      have hGint : IntegrableOn (S.G_a_cell (n_seq j)) B volume :=
        ((G_a_cell_memLp_cube S (n_seq j) _).integrable one_le_two).mono_measure
          (Measure.restrict_mono hB_cube le_rfl)
      have hconst : ∫ _x in B, U_seq j = U_seq j * (volume B).toReal := by
        rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact setIntegral_mono_on hGint (integrableOn_const hB_fin) hB_meas
        fun x hx => (hj x (hB_sub hx)).2
  -- Use measurable representative G' =ᵐ G on cube (M + 1)
  let G' : E3 → ℝ := (hG_memLp M).aestronglyMeasurable.mk G
  have hG'_meas : Measurable G' := (hG_memLp M).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hGG' : G =ᵐ[volume.restrict (cube ((M : ℝ) + 1))] G' :=
    (hG_memLp M).aestronglyMeasurable.ae_eq_mk
  have hG_int_cube : IntegrableOn G (cube ((M : ℝ) + 1)) volume :=
    (hG_memLp M).integrable one_le_two
  -- Lower bound: B_lo = E ∩ {x | G' x < L} has volume 0
  let B_lo : Set E3 := E ∩ {x : E3 | G' x < L}
  have hBlo_meas : MeasurableSet B_lo := hE_meas.inter (measurableSet_lt hG'_meas measurable_const)
  have hBlo_fin : volume B_lo ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (Set.inter_subset_left.trans hE_sub))
      (by rw [Analysis3D.cube_volume (by positivity)]; exact ENNReal.ofReal_lt_top))
  have hBlo_null : volume B_lo = 0 := by
    have h1 := (hB_bounds B_lo hBlo_meas Set.inter_subset_left).1
    have hG_eq : ∫ x in B_lo, G x = ∫ x in B_lo, G' x :=
      setIntegral_congr_ae hBlo_meas <| by
        rw [Filter.EventuallyEq, ae_restrict_iff' (Analysis3D.cube_measurableSet _)] at hGG'
        filter_upwards [hGG'] with x hx hxB
        exact hx (hE_sub hxB.1)
    rw [hG_eq] at h1
    have hG'_int : IntegrableOn G' B_lo volume :=
      (hG_int_cube.congr hGG').mono_measure
        (Measure.restrict_mono (Set.inter_subset_left.trans hE_sub) le_rfl)
    have hdiff_le : ∫ x in B_lo, (L - G' x) ≤ 0 := by
      rw [integral_sub (integrableOn_const hBlo_fin) hG'_int, setIntegral_const,
        Measure.real_def, smul_eq_mul, mul_comm]
      linarith
    have hdiff_nn : 0 ≤ ∫ x in B_lo, (L - G' x) :=
      setIntegral_nonneg hBlo_meas fun x hx => sub_nonneg.mpr hx.2.le
    have hzero : ∫ x in B_lo, (L - G' x) = 0 := le_antisymm hdiff_le hdiff_nn
    have hae_nn : ∀ᵐ x ∂(volume.restrict B_lo), 0 ≤ L - G' x := by
      filter_upwards [ae_restrict_mem hBlo_meas] with x hx
      exact sub_nonneg.mpr hx.2.le
    have hae_eq0 : (fun x => L - G' x) =ᵐ[volume.restrict B_lo] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nn ((integrableOn_const hBlo_fin).sub hG'_int)).mp hzero
    have hae_false : ∀ᵐ x ∂(volume.restrict B_lo), False := by
      filter_upwards [ae_restrict_mem hBlo_meas, hae_eq0] with x hx hx0
      have hgt : 0 < L - G' x := sub_pos.mpr hx.2
      have h0 : L - G' x = 0 := hx0
      linarith
    simpa [Measure.restrict_apply_univ] using (ae_iff.mp hae_false)
  -- Upper bound: B_hi = E ∩ {x | U < G' x} has volume 0
  let B_hi : Set E3 := E ∩ {x : E3 | U < G' x}
  have hBhi_meas : MeasurableSet B_hi := hE_meas.inter (measurableSet_lt measurable_const hG'_meas)
  have hBhi_fin : volume B_hi ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (Set.inter_subset_left.trans hE_sub))
      (by rw [Analysis3D.cube_volume (by positivity)]; exact ENNReal.ofReal_lt_top))
  have hBhi_null : volume B_hi = 0 := by
    have h1 := (hB_bounds B_hi hBhi_meas Set.inter_subset_left).2
    have hG_eq : ∫ x in B_hi, G x = ∫ x in B_hi, G' x :=
      setIntegral_congr_ae hBhi_meas <| by
        rw [Filter.EventuallyEq, ae_restrict_iff' (Analysis3D.cube_measurableSet _)] at hGG'
        filter_upwards [hGG'] with x hx hxB
        exact hx (hE_sub hxB.1)
    rw [hG_eq] at h1
    have hG'_int : IntegrableOn G' B_hi volume :=
      (hG_int_cube.congr hGG').mono_measure
        (Measure.restrict_mono (Set.inter_subset_left.trans hE_sub) le_rfl)
    have hdiff_le : ∫ x in B_hi, (G' x - U) ≤ 0 := by
      rw [integral_sub hG'_int (integrableOn_const hBhi_fin), setIntegral_const,
        Measure.real_def, smul_eq_mul, mul_comm]
      linarith
    have hdiff_nn : 0 ≤ ∫ x in B_hi, (G' x - U) :=
      setIntegral_nonneg hBhi_meas fun x hx => sub_nonneg.mpr hx.2.le
    have hzero : ∫ x in B_hi, (G' x - U) = 0 := le_antisymm hdiff_le hdiff_nn
    have hae_nn : ∀ᵐ x ∂(volume.restrict B_hi), 0 ≤ G' x - U := by
      filter_upwards [ae_restrict_mem hBhi_meas] with x hx
      exact sub_nonneg.mpr hx.2.le
    have hae_eq0 : (fun x => G' x - U) =ᵐ[volume.restrict B_hi] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nn (hG'_int.sub (integrableOn_const hBhi_fin))).mp hzero
    have hae_false : ∀ᵐ x ∂(volume.restrict B_hi), False := by
      filter_upwards [ae_restrict_mem hBhi_meas, hae_eq0] with x hx hx0
      have hgt : 0 < G' x - U := sub_pos.mpr hx.2
      have h0 : G' x - U = 0 := hx0
      linarith
    simpa [Measure.restrict_apply_univ] using (ae_iff.mp hae_false)
  -- Combine G = G' a.e. on cube (M+1), B_lo null, B_hi null
  rw [Filter.EventuallyEq, ae_restrict_iff' (Analysis3D.cube_measurableSet _)] at hGG'
  have hnot_lo : ∀ᵐ x : E3 ∂volume, x ∉ B_lo := compl_mem_ae_iff.mpr (by simpa using hBlo_null)
  have hnot_hi : ∀ᵐ x : E3 ∂volume, x ∉ B_hi := compl_mem_ae_iff.mpr (by simpa using hBhi_null)
  filter_upwards [hGG', hnot_lo, hnot_hi] with x hxeq hlo hhi hxE
  rw [hxeq (hE_sub hxE)]
  constructor
  · by_contra hlt; push Not at hlt; exact hlo ⟨hxE, hlt⟩
  · by_contra hlt; push Not at hlt; exact hhi ⟨hxE, hlt⟩

/-- Stage C: All quantitative properties of `G`, `A`, `V_r`, and the upper power `3/2 - ξ`. -/
private lemma stageC_bounds
    {S : Phi4Setup} (hZ : ZhaoInputs S)
    {G : E3 → ℝ} {n_seq : ℕ → ℕ}
    (hn_mono : StrictMono n_seq) (hn_pos : ∀ j, 1 ≤ n_seq j)
    (hG_memLp : ∀ M : ℕ, MemLp G 2 (volume.restrict (cube ((M : ℝ) + 1))))
    (hweak_Ga : ∀ M : ℕ, ∀ ψ : E3 → ℝ, MemLp ψ 2 (volume.restrict (cube ((M : ℝ) + 1))) →
      Tendsto (fun j => ∫ x in cube ((M : ℝ) + 1), S.G_a_cell (n_seq j) x * ψ x)
        atTop (𝓝 (∫ x in cube ((M : ℝ) + 1), G x * ψ x)))
    (hA_tend : ∀ r : ℝ, 0 < r → Tendsto (fun j => S.A_a (n_seq j) r) atTop (𝓝 (cubeAverage G r)))
    (hrep_comp : ∀ f h : RealTest, HasCompactSupport (f : E3 → ℝ) → HasCompactSupport (h : E3 → ℝ) →
      fieldCov S.criticalLaw f h = ∫ x : E3, ∫ y : E3, f x * h y * G (x - y)) :
    (∀ r : ℝ, 0 < r → 0 < cubeAverage G r) ∧
    (∀ᵐ x : E3 ∂volume, 0 ≤ G x) ∧
    (∀ r : ℝ, 0 < r → r ≤ 1 →
      hZ.c_Z * r⁻¹ ≤ cubeAverage G r ∧ cubeAverage G r ≤ hZ.C_Z * r⁻¹) ∧
    (∀ s R : ℝ, 0 < s → s ≤ R →
      hZ.c_Z * (R / s) ≤ cubeAverage G s / cubeAverage G R ∧
      cubeAverage G s / cubeAverage G R ≤ hZ.C_Z * (R / s) ^ ((3 : ℝ) / 2)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᵐ x : E3 ∂volume, c * cubeAverage G ‖x‖ ≤ G x ∧ G x ≤ C * cubeAverage G ‖x‖) ∧
    (∀ fStar : RealTest, IsProfile fStar →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (r : ℝ) (hr : 0 < r),
          c * cubeAverage G r ≤ fieldVar S.criticalLaw (dilateTest r hr fStar) ∧
          fieldVar S.criticalLaw (dilateTest r hr fStar) ≤ C * cubeAverage G r) ∧
    (∃ xi C : ℝ, 0 < xi ∧ 0 < C ∧
      ∀ s R : ℝ, 1 ≤ s → s ≤ R →
        cubeAverage G s / cubeAverage G R ≤ C * (R / s) ^ ((3 : ℝ) / 2 - xi)) := by
  have hcZ := hZ.hc_Z; have hCZ := hZ.hC_Z
  have hmesh_ev : ∀ r : ℝ, 0 < r → ∀ᶠ j in atTop, mesh (n_seq j) ≤ r := fun r hr =>
    (mesh_tendsto_zero.comp hn_mono.tendsto_atTop).eventually (Iic_mem_nhds hr)
  -- 1. hA_short
  have hA_short : ∀ r : ℝ, 0 < r → r ≤ 1 →
      hZ.c_Z * r⁻¹ ≤ cubeAverage G r ∧ cubeAverage G r ≤ hZ.C_Z * r⁻¹ := by
    intro r hr hr1
    have hcomp := hmesh_ev r hr
    constructor
    · refine ge_of_tendsto (hA_tend r hr) ?_
      filter_upwards [hcomp] with j hj
      exact ((hZ.comp (n_seq j) (hn_pos j)).2 r hj hr1).1
    · refine le_of_tendsto (hA_tend r hr) ?_
      filter_upwards [hcomp] with j hj
      exact ((hZ.comp (n_seq j) (hn_pos j)).2 r hj hr1).2
  -- 2. hA_pos
  have hA_pos : ∀ r : ℝ, 0 < r → 0 < cubeAverage G r := by
    intro r hr
    by_cases hr1 : r ≤ 1
    · have hlo := (hA_short r hr hr1).1
      exact lt_of_lt_of_le (by positivity) hlo
    · push Not at hr1
      have h1 : hZ.c_Z ≤ cubeAverage G 1 := by simpa using (hA_short 1 zero_lt_one le_rfl).1
      have hup : cubeAverage G 1 ≤ hZ.C_Z * r ^ ((3 : ℝ) / 2) * cubeAverage G r := by
        have ht_rhs := (hA_tend r hr).const_mul (hZ.C_Z * r ^ ((3 : ℝ) / 2))
        refine le_of_tendsto_of_tendsto (hA_tend 1 zero_lt_one) ht_rhs ?_
        filter_upwards with j
        have hrg := hZ.rough (n_seq j) (hn_pos j) 1 r (mesh_le_one _) hr1.le
        have h2 := hrg.2.2
        rw [div_one, div_le_iff₀ hrg.1] at h2
        exact h2
      have hpos_coeff : 0 < hZ.C_Z * r ^ ((3 : ℝ) / 2) := by positivity
      nlinarith
  -- 3. hrough
  have hrough : ∀ s R : ℝ, 0 < s → s ≤ R →
      hZ.c_Z * (R / s) ≤ cubeAverage G s / cubeAverage G R ∧
      cubeAverage G s / cubeAverage G R ≤ hZ.C_Z * (R / s) ^ ((3 : ℝ) / 2) := by
    intro s R hs hsR
    have hRpos : 0 < R := lt_of_lt_of_le hs hsR
    have hAR : 0 < cubeAverage G R := hA_pos R hRpos
    constructor
    · rw [le_div_iff₀ hAR]
      refine le_of_tendsto_of_tendsto ((hA_tend R hRpos).const_mul (hZ.c_Z * (R / s))) (hA_tend s hs) ?_
      filter_upwards [hmesh_ev s hs] with j hj
      have hrg := hZ.rough (n_seq j) (hn_pos j) s R hj hsR
      exact (le_div_iff₀ hrg.1).mp hrg.2.1
    · rw [div_le_iff₀ hAR]
      refine le_of_tendsto_of_tendsto (hA_tend s hs)
        ((hA_tend R hRpos).const_mul (hZ.C_Z * (R / s) ^ ((3 : ℝ) / 2))) ?_
      filter_upwards [hmesh_ev s hs] with j hj
      have hrg := hZ.rough (n_seq j) (hn_pos j) s R hj hsR
      exact (div_le_iff₀ hrg.1).mp hrg.2.2
  -- 4. hG_nonneg_ae (and dyadic shell bounds for hG_comp)
  have hG_comp : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᵐ x : E3 ∂volume, c * cubeAverage G ‖x‖ ≤ G x ∧ G x ≤ C * cubeAverage G ‖x‖ := by
    let c_shell : ℝ := hZ.c_Z * (hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * hZ.c_Z
    let C_shell : ℝ := hZ.C_Z ^ 2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * max (hZ.c_Z⁻¹) (hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2))
    have hc_pos : 0 < c_shell := by dsimp [c_shell]; positivity
    have hC_pos : 0 < C_shell := by
      dsimp [C_shell]
      have : 0 < max (hZ.c_Z⁻¹) (hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2)) :=
        lt_of_lt_of_le (inv_pos.mpr hcZ) (le_max_left _ _)
      positivity
    refine ⟨c_shell, C_shell, hc_pos, hC_pos, ?_⟩
    let Shell (m : ℤ) : Set E3 := {x : E3 | (2 : ℝ) ^ m ≤ supNorm x ∧ supNorm x ≤ (2 : ℝ) ^ (m + 1)}
    have hShell_ae : ∀ m : ℤ, ∀ᵐ x : E3 ∂volume, x ∈ Shell m →
        c_shell * cubeAverage G ‖x‖ ≤ G x ∧ G x ≤ C_shell * cubeAverage G ‖x‖ := by
      intro m
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have h2m1_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      let M : ℕ := Nat.ceil ((2 : ℝ) ^ (m + 1))
      have hShell_meas : MeasurableSet (Shell m) :=
        (measurableSet_le measurable_const Analysis3D.continuous_supNorm.measurable).inter
          (measurableSet_le Analysis3D.continuous_supNorm.measurable measurable_const)
      have hShell_sub : Shell m ⊆ cube ((M : ℝ) + 1) := fun x hx => by
        change supNorm x ≤ (M : ℝ) + 1
        have := Nat.le_ceil ((2 : ℝ) ^ (m + 1))
        linarith [hx.2]
      let L_seq (j : ℕ) : ℝ := hZ.c_Z * (hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * S.A_a (n_seq j) ((2 : ℝ) ^ m)
      let U_seq (j : ℕ) : ℝ := hZ.C_Z ^ 2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * S.A_a (n_seq j) ((2 : ℝ) ^ (m + 1))
      have hL_tend : Tendsto L_seq atTop (𝓝 (hZ.c_Z * (hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ *
          cubeAverage G ((2 : ℝ) ^ m))) := (hA_tend _ h2m_pos).const_mul _
      have hU_tend : Tendsto U_seq atTop (𝓝 (hZ.C_Z ^ 2 * (2 : ℝ) ^ ((3 : ℝ) / 2) *
          cubeAverage G ((2 : ℝ) ^ (m + 1)))) := (hA_tend _ h2m1_pos).const_mul _
      have hbound_ev : ∀ᶠ j in atTop, ∀ x ∈ Shell m,
          L_seq j ≤ S.G_a_cell (n_seq j) x ∧ S.G_a_cell (n_seq j) x ≤ U_seq j := by
        filter_upwards [hmesh_ev ((2 : ℝ) ^ m) h2m_pos] with j hj x hx
        have hmax : max (supNorm x) (mesh (n_seq j)) = supNorm x := max_eq_left (hj.trans hx.1)
        have hcomp := (hZ.comp (n_seq j) (hn_pos j)).1 x
        rw [hmax] at hcomp
        have hrg1 := hZ.rough (n_seq j) (hn_pos j) ((2 : ℝ) ^ m) (supNorm x) hj hx.1
        have hrg2 := hZ.rough (n_seq j) (hn_pos j) (supNorm x) ((2 : ℝ) ^ (m + 1)) (hj.trans hx.1) hx.2
        have hsup_pos : 0 < supNorm x := lt_of_lt_of_le h2m_pos hx.1
        have h2m1_eq : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) m
        have hratio1 : supNorm x / (2 : ℝ) ^ m ≤ 2 := by
          rw [div_le_iff₀ h2m_pos]
          linarith [hx.2, h2m1_eq]
        have hratio2 : (2 : ℝ) ^ (m + 1) / supNorm x ≤ 2 := by
          rw [div_le_iff₀ hsup_pos]
          linarith [hx.1, h2m1_eq]
        constructor
        · have hup1 : S.A_a (n_seq j) ((2 : ℝ) ^ m) ≤
              hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2) * S.A_a (n_seq j) (supNorm x) := by
            have h1 := (div_le_iff₀ hrg1.1).mp hrg1.2.2
            have h2 : (supNorm x / (2 : ℝ) ^ m) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hratio1 (by norm_num)
            exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCZ.le) hrg1.1.le)
          have hA_lo : (hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * S.A_a (n_seq j) ((2 : ℝ) ^ m) ≤
              S.A_a (n_seq j) (supNorm x) := by
            rw [inv_mul_le_iff₀ (by positivity)]
            exact hup1
          calc L_seq j = hZ.c_Z * ((hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * S.A_a (n_seq j) ((2 : ℝ) ^ m)) := by
                dsimp [L_seq]; ring
            _ ≤ hZ.c_Z * S.A_a (n_seq j) (supNorm x) := mul_le_mul_of_nonneg_left hA_lo hcZ.le
            _ ≤ S.G_a_cell (n_seq j) x := hcomp.1
        · have hA_hi : S.A_a (n_seq j) (supNorm x) ≤
              hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2) * S.A_a (n_seq j) ((2 : ℝ) ^ (m + 1)) := by
            have h1 := (div_le_iff₀ hrg2.1).mp hrg2.2.2
            have h2 : ((2 : ℝ) ^ (m + 1) / supNorm x) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hratio2 (by norm_num)
            exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCZ.le) hrg2.1.le)
          calc S.G_a_cell (n_seq j) x ≤ hZ.C_Z * S.A_a (n_seq j) (supNorm x) := hcomp.2
            _ ≤ hZ.C_Z * (hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2) * S.A_a (n_seq j) ((2 : ℝ) ^ (m + 1))) :=
                mul_le_mul_of_nonneg_left hA_hi hCZ.le
            _ = U_seq j := by dsimp [U_seq]; ring
      have hae_m := ae_bounds_of_weak_L2 hG_memLp hweak_Ga hShell_meas hShell_sub hL_tend hU_tend hbound_ev
      filter_upwards [hae_m] with x hxm hxS
      obtain ⟨hGlo, hGhi⟩ := hxm hxS
      have hnx_ge : (2 : ℝ) ^ m ≤ ‖x‖ := hxS.1.trans (Analysis3D.supNorm_le_norm x)
      have hsq3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hnx_le : ‖x‖ ≤ 2 * (2 : ℝ) ^ (m + 1) := by
        calc ‖x‖ ≤ Real.sqrt 3 * supNorm x := Analysis3D.norm_le_sqrt_three_mul_supNorm x
          _ ≤ 2 * (2 : ℝ) ^ (m + 1) := mul_le_mul hsq3 hxS.2 (by linarith [hxS.1]) (by norm_num)
      have hnx_pos : 0 < ‖x‖ := lt_of_lt_of_le h2m_pos hnx_ge
      constructor
      · have hrg := (hrough ((2 : ℝ) ^ m) ‖x‖ h2m_pos hnx_ge).1
        have hratio_ge1 : 1 ≤ ‖x‖ / (2 : ℝ) ^ m := (one_le_div h2m_pos).mpr hnx_ge
        have hAm_ge : hZ.c_Z * cubeAverage G ‖x‖ ≤ cubeAverage G ((2 : ℝ) ^ m) := by
          have h1 := (le_div_iff₀ (hA_pos ‖x‖ hnx_pos)).mp hrg
          have h2 : hZ.c_Z * cubeAverage G ‖x‖ ≤ hZ.c_Z * (‖x‖ / (2 : ℝ) ^ m) * cubeAverage G ‖x‖ :=
            (show hZ.c_Z * cubeAverage G ‖x‖ = hZ.c_Z * 1 * cubeAverage G ‖x‖ by ring) ▸
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_ge1 hcZ.le)
                (hA_pos ‖x‖ hnx_pos).le
          exact h2.trans h1
        calc c_shell * cubeAverage G ‖x‖
            = hZ.c_Z * (hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * (hZ.c_Z * cubeAverage G ‖x‖) := by
              dsimp [c_shell]; ring
          _ ≤ hZ.c_Z * (hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * cubeAverage G ((2 : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hAm_ge (by positivity)
          _ ≤ G x := hGlo
      · have hAm1_le : cubeAverage G ((2 : ℝ) ^ (m + 1)) ≤
            max (hZ.c_Z⁻¹) (hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2)) * cubeAverage G ‖x‖ := by
          rcases le_total ‖x‖ ((2 : ℝ) ^ (m + 1)) with hle | hge
          · have hrg := (hrough ‖x‖ ((2 : ℝ) ^ (m + 1)) hnx_pos hle).1
            have h1 := (le_div_iff₀ (hA_pos _ h2m1_pos)).mp hrg
            have hratio : 1 ≤ (2 : ℝ) ^ (m + 1) / ‖x‖ := (one_le_div hnx_pos).mpr hle
            have h2 : hZ.c_Z * cubeAverage G ((2 : ℝ) ^ (m + 1)) ≤ cubeAverage G ‖x‖ := by
              have hle' : hZ.c_Z * cubeAverage G ((2 : ℝ) ^ (m + 1)) ≤
                  hZ.c_Z * ((2 : ℝ) ^ (m + 1) / ‖x‖) * cubeAverage G ((2 : ℝ) ^ (m + 1)) :=
                (show hZ.c_Z * cubeAverage G ((2 : ℝ) ^ (m + 1)) =
                    hZ.c_Z * 1 * cubeAverage G ((2 : ℝ) ^ (m + 1)) by ring) ▸
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hcZ.le)
                    (hA_pos _ h2m1_pos).le
              exact hle'.trans h1
            have h3 : cubeAverage G ((2 : ℝ) ^ (m + 1)) ≤ hZ.c_Z⁻¹ * cubeAverage G ‖x‖ := by
              rw [le_inv_mul_iff₀ hcZ]; exact h2
            exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hA_pos ‖x‖ hnx_pos).le)
          · have hrg := (hrough ((2 : ℝ) ^ (m + 1)) ‖x‖ h2m1_pos hge).2
            have h1 := (div_le_iff₀ (hA_pos ‖x‖ hnx_pos)).mp hrg
            have hratio : ‖x‖ / (2 : ℝ) ^ (m + 1) ≤ 2 := (div_le_iff₀ h2m1_pos).mpr hnx_le
            have hpow : (‖x‖ / (2 : ℝ) ^ (m + 1)) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hratio (by norm_num)
            have h2 : cubeAverage G ((2 : ℝ) ^ (m + 1)) ≤
                hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2) * cubeAverage G ‖x‖ :=
              h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCZ.le)
                (hA_pos ‖x‖ hnx_pos).le)
            exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hA_pos ‖x‖ hnx_pos).le)
        calc G x ≤ hZ.C_Z ^ 2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * cubeAverage G ((2 : ℝ) ^ (m + 1)) := hGhi
          _ ≤ hZ.C_Z ^ 2 * (2 : ℝ) ^ ((3 : ℝ) / 2) *
                (max (hZ.c_Z⁻¹) (hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2)) * cubeAverage G ‖x‖) :=
              mul_le_mul_of_nonneg_left hAm1_le (by positivity)
          _ = C_shell * cubeAverage G ‖x‖ := by dsimp [C_shell]; ring
    have hall_shells : ∀ᵐ x : E3 ∂volume, ∀ m : ℤ, x ∈ Shell m →
        c_shell * cubeAverage G ‖x‖ ≤ G x ∧ G x ≤ C_shell * cubeAverage G ‖x‖ :=
      ae_all_iff.mpr hShell_ae
    have hne0 : ∀ᵐ x : E3 ∂volume, x ≠ (0 : E3) :=
      ae_iff.mpr (by simpa using measure_singleton (0 : E3))
    filter_upwards [hall_shells, hne0] with x hx hx0
    have hsup_pos : 0 < supNorm x := by
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hle := Analysis3D.norm_le_sqrt_three_mul_supNorm x
      by_contra hle0; push Not at hle0
      have : Real.sqrt 3 * supNorm x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hle0
      linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let m : ℤ := Int.floor (Real.log (supNorm x) / Real.log 2)
    have hm1 : (m : ℝ) ≤ Real.log (supNorm x) / Real.log 2 := Int.floor_le _
    have hm2 : Real.log (supNorm x) / Real.log 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hxS : x ∈ Shell m := by
      constructor
      · have h1 : Real.log 2 * (m : ℝ) ≤ Real.log (supNorm x) := by
          have := mul_le_mul_of_nonneg_left hm1 hlog2.le
          rwa [mul_div_cancel₀ _ hlog2.ne'] at this
        have h2 := Real.exp_le_exp.mpr h1
        rwa [Real.exp_log hsup_pos, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_intCast] at h2
      · have h1 : Real.log (supNorm x) ≤ Real.log 2 * ((m : ℝ) + 1) := by
          have := mul_le_mul_of_nonneg_left hm2.le hlog2.le
          rwa [mul_div_cancel₀ _ hlog2.ne'] at this
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log hsup_pos, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
        have hcast : ((m : ℝ) + 1) = ((m + 1 : ℤ) : ℝ) := by push_cast; ring
        rwa [hcast, Real.rpow_intCast] at h2
    exact hx m hxS
  -- 5. hG_nonneg_ae immediately follows from hG_comp + hA_pos!
  have hG_nonneg_ae : ∀ᵐ x : E3 ∂volume, 0 ≤ G x := by
    obtain ⟨c, _, hc, _, hcomp⟩ := hG_comp
    have hne0 : ∀ᵐ x : E3 ∂volume, x ≠ (0 : E3) :=
      ae_iff.mpr (by simpa using measure_singleton (0 : E3))
    filter_upwards [hcomp, hne0] with x hx hx0
    exact le_trans (mul_nonneg hc.le (hA_pos ‖x‖ (norm_pos_iff.mpr hx0)).le) hx.1
  -- 6. hV_comp
  have hV_comp : ∀ fStar : RealTest, IsProfile fStar →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (r : ℝ) (hr : 0 < r),
          c * cubeAverage G r ≤ fieldVar S.criticalLaw (dilateTest r hr fStar) ∧
          fieldVar S.criticalLaw (dilateTest r hr fStar) ≤ C * cubeAverage G r := by
    intro fStar ⟨hf_comp, hf_nn, hf_int⟩
    obtain ⟨c_comp, C_comp, hc_comp, hC_comp, hcomp_ae⟩ := hG_comp
    obtain ⟨K₀, hK₀⟩ := hf_comp.isCompact.isBounded.subset_closedBall (0 : E3)
    let K : ℝ := max K₀ 1
    have hK1 : 1 ≤ K := le_max_right _ _
    have hK_pos : 0 < K := by linarith
    have hf_ball : tsupport (fStar : E3 → ℝ) ⊆ Metric.closedBall (0 : E3) K :=
      hK₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    let Mf : ℝ := max (SchwartzMap.seminorm ℝ 0 0 fStar) 1
    have hMf_pos : 0 < Mf := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hMf_le : ∀ x : E3, fStar x ≤ Mf := fun x =>
      ((le_abs_self _).trans (realTest_abs_le fStar x)).trans (le_max_left _ _)
    have hI_int : IntegrableOn (fun w : E3 => ‖w‖ ^ (-(3 : ℝ) / 2))
        (Metric.closedBall (0 : E3) (2 * K)) volume := by
      simpa only [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring] using
        Analysis3D.integrableOn_norm_rpow_closedBall (p := (3 : ℝ) / 2) (R := 2 * K)
          (by norm_num) (by norm_num) (by positivity)
    let I_K : ℝ := ∫ w in Metric.closedBall (0 : E3) (2 * K), ‖w‖ ^ (-(3 : ℝ) / 2)
    have hIK_pos : 0 < I_K := by
      -- On closedBall 0 (2K), ‖w‖^(-3/2) ≥ (2K)^(-3/2) > 0 a.e.
      have hvol_pos : 0 < (volume (Metric.closedBall (0 : E3) (2 * K))).toReal := by
        rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
        positivity
      have hlo : (2 * K) ^ (-(3 : ℝ) / 2) * (volume (Metric.closedBall (0 : E3) (2 * K))).toReal ≤ I_K := by
        have hconst : ∫ _w in Metric.closedBall (0 : E3) (2 * K), (2 * K) ^ (-(3 : ℝ) / 2) =
            (2 * K) ^ (-(3 : ℝ) / 2) * (volume (Metric.closedBall (0 : E3) (2 * K))).toReal := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
        rw [← hconst]
        refine integral_mono_ae
          (integrableOn_const (measure_closedBall_lt_top (x := (0 : E3)) (r := 2 * K)).ne) hI_int ?_
        have hne0 : ∀ᵐ w : E3 ∂volume, w ≠ (0 : E3) :=
          ae_iff.mpr (by simpa using measure_singleton (0 : E3))
        filter_upwards [ae_restrict_of_ae hne0,
          ae_restrict_mem (Metric.isClosed_closedBall (x := (0 : E3)) (ε := 2 * K)).measurableSet] with w hw0 hwB
        rw [Metric.mem_closedBall, dist_zero_right] at hwB
        have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by positivity), Real.rpow_neg hnw.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hnw _) (Real.rpow_le_rpow hnw.le hwB (by norm_num))
      exact lt_of_lt_of_le (by positivity) hlo
    let c_V : ℝ := c_comp * hZ.c_Z * (hZ.C_Z * (2 * K) ^ ((3 : ℝ) / 2))⁻¹
    let C_V : ℝ := C_comp * hZ.C_Z * (2 * K) ^ ((3 : ℝ) / 2) * hZ.c_Z⁻¹ * Mf * I_K
    refine ⟨c_V, C_V, by dsimp [c_V]; positivity, by dsimp [C_V]; positivity, fun r hr => ?_⟩
    -- dilateTest r hr fStar has compact support
    have hdil_comp : HasCompactSupport (dilateTest r hr fStar : E3 → ℝ) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (r * K)) ?_
      intro x hx
      rw [Function.mem_support, Witness.dilateTest_apply] at hx
      have hne : fStar (r⁻¹ • x) ≠ 0 := fun h => hx (by rw [h, mul_zero])
      have hmem := hf_ball (subset_tsupport _ hne)
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hmem
      rw [Metric.mem_closedBall, dist_zero_right]
      have := mul_le_mul_of_nonneg_left hmem hr.le
      rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this
    -- Change of variables x = r • u, y = r • v in fieldVar
    have hV_eq : fieldVar S.criticalLaw (dilateTest r hr fStar) =
        ∫ u : E3, ∫ v : E3, fStar u * fStar v * G (r • (u - v)) := by
      unfold fieldVar
      rw [hrep_comp _ _ hdil_comp hdil_comp]
      have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
      have hrpow : r ^ (-3 : ℝ) * r ^ (3 : ℕ) = 1 := by
        rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr]; norm_num
      have hinner : ∀ x : E3,
          (∫ y : E3, dilateTest r hr fStar x * dilateTest r hr fStar y * G (x - y)) =
          dilateTest r hr fStar x * ∫ v : E3, fStar v * G (x - r • v) := fun x => by
        have h1 : (fun y : E3 => dilateTest r hr fStar x * dilateTest r hr fStar y * G (x - y)) =
            fun y => (dilateTest r hr fStar x * r ^ (-3 : ℝ)) * (fStar (r⁻¹ • y) * G (x - y)) := by
          funext y; rw [Witness.dilateTest_apply r hr fStar y]; ring
        rw [h1, integral_const_mul]
        have h2 : (∫ y : E3, fStar (r⁻¹ • y) * G (x - y)) =
            r ^ (3 : ℕ) * ∫ v : E3, fStar v * G (x - r • v) := by
          let g : E3 → ℝ := fun v => fStar v * G (x - r • v)
          have hrewrite : (fun y : E3 => fStar (r⁻¹ • y) * G (x - y)) = fun y : E3 => g (r⁻¹ • y) := by
            funext y; dsimp [g]; simp [smul_inv_smul₀ hr.ne']
          rw [hrewrite, Measure.integral_comp_smul_of_nonneg (μ := volume) g r⁻¹ (hR := inv_nonneg.mpr hr.le)]
          rw [hdim, inv_pow, inv_inv, smul_eq_mul]
        rw [h2]
        calc dilateTest r hr fStar x * r ^ (-3 : ℝ) * (r ^ (3 : ℕ) * ∫ v : E3, fStar v * G (x - r • v))
            = dilateTest r hr fStar x * (r ^ (-3 : ℝ) * r ^ (3 : ℕ)) *
                ∫ v : E3, fStar v * G (x - r • v) := by ring
          _ = dilateTest r hr fStar x * ∫ v : E3, fStar v * G (x - r • v) := by rw [hrpow, mul_one]
      simp_rw [hinner]
      have houter : (fun x : E3 => dilateTest r hr fStar x * ∫ v : E3, fStar v * G (x - r • v)) =
          fun x => r ^ (-3 : ℝ) * (fStar (r⁻¹ • x) * ∫ v : E3, fStar v * G (x - r • v)) := by
        funext x; rw [Witness.dilateTest_apply]; ring
      rw [houter, integral_const_mul]
      have h3 : (∫ x : E3, fStar (r⁻¹ • x) * ∫ v : E3, fStar v * G (x - r • v)) =
          r ^ (3 : ℕ) * ∫ u : E3, fStar u * ∫ v : E3, fStar v * G (r • u - r • v) := by
        let g : E3 → ℝ := fun u => fStar u * ∫ v : E3, fStar v * G (r • u - r • v)
        have hrewrite : (fun x : E3 => fStar (r⁻¹ • x) * ∫ v : E3, fStar v * G (x - r • v)) =
            fun x : E3 => g (r⁻¹ • x) := by
          funext x; dsimp [g]; simp [smul_inv_smul₀ hr.ne']
        rw [hrewrite, Measure.integral_comp_smul_of_nonneg (μ := volume) g r⁻¹ (hR := inv_nonneg.mpr hr.le)]
        rw [hdim, inv_pow, inv_inv, smul_eq_mul]
      rw [h3, ← mul_assoc, hrpow, one_mul]
      congr 1; ext u
      rw [← integral_const_mul]
      congr 1; ext v; rw [← smul_sub, mul_assoc]
    rw [hV_eq]
    -- QuasiMeasurePreserving for z ↦ r • z
    have hqmp_smul : QuasiMeasurePreserving (fun z : E3 => r • z) volume volume := by
      have hmeas : Measurable (fun z : E3 => r • z) := (continuous_const_smul r).measurable
      refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hvol => ?_⟩
      rw [Measure.map_apply hmeas hs]
      let f_lin : E3 →ₗ[ℝ] E3 := r⁻¹ • LinearMap.id
      have hpre : (fun z : E3 => r • z) ⁻¹' s = f_lin '' s := by
        ext z
        simp only [Set.mem_preimage, Set.mem_image, f_lin, LinearMap.smul_apply, LinearMap.id_apply]
        constructor
        · intro hz; exact ⟨r • z, hz, inv_smul_smul₀ hr.ne' z⟩
        · rintro ⟨x, hx, rfl⟩; rwa [smul_inv_smul₀ hr.ne']
      rw [hpre, Measure.addHaar_image_linearMap, hvol, mul_zero]
    have hqmp_v : ∀ u : E3, QuasiMeasurePreserving (fun v : E3 => r • (u - v)) volume volume := fun u =>
      hqmp_smul.comp (Measure.measurePreserving_sub_left volume u).quasiMeasurePreserving
    have hne0_ae : ∀ᵐ z : E3 ∂volume, z ≠ (0 : E3) :=
      ae_iff.mpr (by simpa using measure_singleton (0 : E3))
    have hinner_bounds : ∀ u ∈ Metric.closedBall (0 : E3) K,
        c_V * cubeAverage G r * fStar u ≤ ∫ v : E3, fStar u * fStar v * G (r • (u - v)) ∧
        ∫ v : E3, fStar u * fStar v * G (r • (u - v)) ≤ C_V * cubeAverage G r * fStar u := by
      intro u hu
      have hcomp_v := (hqmp_v u).ae hcomp_ae
      have hne0_v := (hqmp_v u).ae hne0_ae
      have hupper_pt : ∀ᵐ v : E3 ∂volume,
          fStar u * fStar v * G (r • (u - v)) ≤
          (C_comp * hZ.C_Z * (2 * K) ^ ((3 : ℝ) / 2) * hZ.c_Z⁻¹ * cubeAverage G r * Mf * fStar u) *
            ((Metric.closedBall (0 : E3) (2 * K)).indicator (fun w : E3 => ‖w‖ ^ (-(3 : ℝ) / 2)) (u - v)) := by
        filter_upwards [hcomp_v, hne0_v] with v hv hvn0
        by_cases hvB : v ∈ Metric.closedBall (0 : E3) K
        · have huv_B : u - v ∈ Metric.closedBall (0 : E3) (2 * K) := by
            rw [Metric.mem_closedBall, dist_zero_right] at hu hvB ⊢
            calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
              _ ≤ 2 * K := by linarith
          rw [Set.indicator_of_mem huv_B]
          have huv_pos : 0 < ‖u - v‖ := by
            have hne : u - v ≠ 0 := fun h => hvn0 (by simp [h])
            exact norm_pos_iff.mpr hne
          have hnorm_smul : ‖r • (u - v)‖ = r * ‖u - v‖ := by
            rw [norm_smul, Real.norm_of_nonneg hr.le]
          rw [hnorm_smul] at hv
          have hle2Kr : r * ‖u - v‖ ≤ 2 * K * r := by
            rw [Metric.mem_closedBall, dist_zero_right] at huv_B
            nlinarith
          have hrg1 := (hrough (r * ‖u - v‖) (2 * K * r) (by positivity) hle2Kr).2
          have hrg2 := (hrough r (2 * K * r) hr (by nlinarith)).1
          have hA2Kr : cubeAverage G (2 * K * r) ≤ hZ.c_Z⁻¹ * cubeAverage G r := by
            have h1 := (le_div_iff₀ (hA_pos _ (by positivity))).mp hrg2
            have h2 : 1 ≤ 2 * K * r / r := by rw [one_le_div hr]; nlinarith
            have h3 : hZ.c_Z * cubeAverage G (2 * K * r) ≤ cubeAverage G r :=
              ((show hZ.c_Z * cubeAverage G (2 * K * r) = hZ.c_Z * 1 * cubeAverage G (2 * K * r) by ring) ▸
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hcZ.le)
                  (hA_pos _ (by positivity)).le).trans h1
            rw [le_inv_mul_iff₀ hcZ]; exact h3
          have hAruv : cubeAverage G (r * ‖u - v‖) ≤
              hZ.C_Z * (2 * K) ^ ((3 : ℝ) / 2) * hZ.c_Z⁻¹ * cubeAverage G r * ‖u - v‖ ^ (-(3 : ℝ) / 2) := by
            have h1 := (div_le_iff₀ (hA_pos _ (by positivity))).mp hrg1
            have hrat : 2 * K * r / (r * ‖u - v‖) = (2 * K) * ‖u - v‖⁻¹ := by field_simp
            rw [hrat, Real.mul_rpow (by positivity) (inv_nonneg.mpr huv_pos.le),
              Real.inv_rpow huv_pos.le, ← Real.rpow_neg huv_pos.le,
              show -((3 : ℝ) / 2) = -(3 : ℝ) / 2 by ring] at h1
            calc cubeAverage G (r * ‖u - v‖)
                ≤ hZ.C_Z * ((2 * K) ^ ((3 : ℝ) / 2) * ‖u - v‖ ^ (-(3 : ℝ) / 2)) * cubeAverage G (2 * K * r) := h1
              _ ≤ hZ.C_Z * ((2 * K) ^ ((3 : ℝ) / 2) * ‖u - v‖ ^ (-(3 : ℝ) / 2)) * (hZ.c_Z⁻¹ * cubeAverage G r) :=
                  mul_le_mul_of_nonneg_left hA2Kr (by positivity)
              _ = hZ.C_Z * (2 * K) ^ ((3 : ℝ) / 2) * hZ.c_Z⁻¹ * cubeAverage G r * ‖u - v‖ ^ (-(3 : ℝ) / 2) := by ring
          have hG_hi : G (r • (u - v)) ≤
              C_comp * hZ.C_Z * (2 * K) ^ ((3 : ℝ) / 2) * hZ.c_Z⁻¹ * cubeAverage G r * ‖u - v‖ ^ (-(3 : ℝ) / 2) :=
            hv.2.trans ((mul_le_mul_of_nonneg_left hAruv hC_comp.le).trans_eq (by ring))
          have hff : 0 ≤ fStar u * fStar v := mul_nonneg (hf_nn u) (hf_nn v)
          calc fStar u * fStar v * G (r • (u - v))
              ≤ fStar u * fStar v * (C_comp * hZ.C_Z * (2 * K) ^ ((3 : ℝ) / 2) * hZ.c_Z⁻¹ *
                  cubeAverage G r * ‖u - v‖ ^ (-(3 : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_left hG_hi hff
            _ ≤ fStar u * Mf * (C_comp * hZ.C_Z * (2 * K) ^ ((3 : ℝ) / 2) * hZ.c_Z⁻¹ *
                  cubeAverage G r * ‖u - v‖ ^ (-(3 : ℝ) / 2)) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMf_le v) (hf_nn u)) ?_
                have := hA_pos r hr; positivity
            _ = (C_comp * hZ.C_Z * (2 * K) ^ ((3 : ℝ) / 2) * hZ.c_Z⁻¹ * cubeAverage G r * Mf * fStar u) *
                  ‖u - v‖ ^ (-(3 : ℝ) / 2) := by ring
        · have hf0 : fStar v = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hvB (hf_ball hm))
          rw [hf0, mul_zero, zero_mul]
          have := hA_pos r hr; have := hf_nn u
          exact mul_nonneg (by positivity)
            (Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _)
      have hdom_int : Integrable (fun v : E3 =>
          (C_comp * hZ.C_Z * (2 * K) ^ ((3 : ℝ) / 2) * hZ.c_Z⁻¹ * cubeAverage G r * Mf * fStar u) *
            ((Metric.closedBall (0 : E3) (2 * K)).indicator (fun w : E3 => ‖w‖ ^ (-(3 : ℝ) / 2)) (u - v)))
          volume := by
        have h1 : Integrable ((Metric.closedBall (0 : E3) (2 * K)).indicator
            (fun w : E3 => ‖w‖ ^ (-(3 : ℝ) / 2))) volume :=
          (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr hI_int
        have h2 := (Measure.measurePreserving_sub_left (volume : Measure E3) u).integrable_comp_of_integrable h1
        exact h2.const_mul _
      have hfG_int : Integrable (fun v : E3 => fStar u * fStar v * G (r • (u - v))) volume := by
        have hmeas : AEStronglyMeasurable (fun v : E3 => fStar u * fStar v * G (r • (u - v))) volume := by
          have hG_m : AEStronglyMeasurable (fun v : E3 => G (r • (u - v))) volume := by
            have hG_aem : AEStronglyMeasurable G volume := by
              -- G is locally integrable, hence AEStronglyMeasurable on volume
              have hball : ∀ M : ℕ, AEStronglyMeasurable G (volume.restrict (cube ((M : ℝ) + 1))) :=
                fun M => (hG_memLp M).aestronglyMeasurable
              have huniv : (⋃ M : ℕ, cube ((M : ℝ) + 1)) = Set.univ := by
                ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
                exact ⟨Nat.ceil (supNorm x), by change supNorm x ≤ _; linarith [Nat.le_ceil (supNorm x)]⟩
              rw [← Measure.restrict_univ (μ := volume), ← huniv]
              exact aestronglyMeasurable_iUnion_iff.mpr hball
            exact hG_aem.comp_quasiMeasurePreserving (hqmp_v u)
          exact ((continuous_const.mul fStar.continuous).aestronglyMeasurable).mul hG_m
        refine hdom_int.mono' hmeas ?_
        filter_upwards [hupper_pt, (hqmp_v u).ae hG_nonneg_ae] with v hvup hvnn
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hf_nn u) (hf_nn v)) hvnn)]
        exact hvup
      constructor
      · -- Lower bound: c_V * A r * fStar u * fStar v ≤ fStar u * fStar v * G (r • (u - v)) a.e.
        have hlo_pt : ∀ᵐ v : E3 ∂volume,
            c_V * cubeAverage G r * fStar u * fStar v ≤ fStar u * fStar v * G (r • (u - v)) := by
          filter_upwards [hcomp_v, hne0_v] with v hv hvn0
          by_cases hvB : v ∈ Metric.closedBall (0 : E3) K
          · have huv_B : ‖u - v‖ ≤ 2 * K := by
              rw [Metric.mem_closedBall, dist_zero_right] at hu hvB
              calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le _ _
                _ ≤ 2 * K := by linarith
            have huv_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (fun h => hvn0 (by simp [h]))
            have hnorm_smul : ‖r • (u - v)‖ = r * ‖u - v‖ := by
              rw [norm_smul, Real.norm_of_nonneg hr.le]
            rw [hnorm_smul] at hv
            have hrg1 := (hrough (r * ‖u - v‖) (2 * K * r) (by positivity) (by nlinarith)).1
            have hrg2 := (hrough r (2 * K * r) hr (by nlinarith)).2
            have hA2Kr : (hZ.C_Z * (2 * K) ^ ((3 : ℝ) / 2))⁻¹ * cubeAverage G r ≤ cubeAverage G (2 * K * r) := by
              have h1 := (div_le_iff₀ (hA_pos _ (by positivity))).mp hrg2
              have hrat : 2 * K * r / r = 2 * K := by field_simp
              rw [hrat] at h1
              rw [inv_mul_le_iff₀ (by positivity)]; exact h1
            have hAruv : hZ.c_Z * (hZ.C_Z * (2 * K) ^ ((3 : ℝ) / 2))⁻¹ * cubeAverage G r ≤
                cubeAverage G (r * ‖u - v‖) := by
              have h1 := (le_div_iff₀ (hA_pos _ (by positivity))).mp hrg1
              have h2 : 1 ≤ 2 * K * r / (r * ‖u - v‖) := (one_le_div (by positivity)).mpr (by nlinarith)
              have h3 : hZ.c_Z * cubeAverage G (2 * K * r) ≤ cubeAverage G (r * ‖u - v‖) :=
                ((show hZ.c_Z * cubeAverage G (2 * K * r) = hZ.c_Z * 1 * cubeAverage G (2 * K * r) by ring) ▸
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hcZ.le)
                    (hA_pos _ (by positivity)).le).trans h1
              calc hZ.c_Z * (hZ.C_Z * (2 * K) ^ ((3 : ℝ) / 2))⁻¹ * cubeAverage G r
                  = hZ.c_Z * ((hZ.C_Z * (2 * K) ^ ((3 : ℝ) / 2))⁻¹ * cubeAverage G r) := by ring
                _ ≤ hZ.c_Z * cubeAverage G (2 * K * r) := mul_le_mul_of_nonneg_left hA2Kr hcZ.le
                _ ≤ cubeAverage G (r * ‖u - v‖) := h3
            have hG_lo : c_V * cubeAverage G r ≤ G (r • (u - v)) := by
              calc c_V * cubeAverage G r
                  = c_comp * (hZ.c_Z * (hZ.C_Z * (2 * K) ^ ((3 : ℝ) / 2))⁻¹ * cubeAverage G r) := by
                    dsimp [c_V]; ring
                _ ≤ c_comp * cubeAverage G (r * ‖u - v‖) := mul_le_mul_of_nonneg_left hAruv hc_comp.le
                _ ≤ G (r • (u - v)) := hv.1
            have := mul_le_mul_of_nonneg_left hG_lo (mul_nonneg (hf_nn u) (hf_nn v))
            linarith
          · have hf0 : fStar v = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hvB (hf_ball hm))
            simp [hf0]
        have hlo_int := (fStar.integrable (μ := volume)).const_mul (c_V * cubeAverage G r * fStar u)
        calc c_V * cubeAverage G r * fStar u
            = ∫ v : E3, c_V * cubeAverage G r * fStar u * fStar v := by
              rw [integral_const_mul, hf_int, mul_one]
          _ ≤ ∫ v : E3, fStar u * fStar v * G (r • (u - v)) :=
              integral_mono_ae hlo_int hfG_int hlo_pt
      · -- Upper bound: integrate hupper_pt
        have hdom_eval : ∫ v : E3,
            (C_comp * hZ.C_Z * (2 * K) ^ ((3 : ℝ) / 2) * hZ.c_Z⁻¹ * cubeAverage G r * Mf * fStar u) *
              ((Metric.closedBall (0 : E3) (2 * K)).indicator (fun w : E3 => ‖w‖ ^ (-(3 : ℝ) / 2)) (u - v)) =
            C_V * cubeAverage G r * fStar u := by
          rw [integral_const_mul, integral_sub_left_eq_self
            ((Metric.closedBall (0 : E3) (2 * K)).indicator (fun w : E3 => ‖w‖ ^ (-(3 : ℝ) / 2))) volume u,
            integral_indicator Metric.isClosed_closedBall.measurableSet]
          dsimp [C_V, I_K]; ring
        rw [← hdom_eval]
        exact integral_mono_ae hfG_int hdom_int hupper_pt
    -- Integrate over u!
    have houter_int : Integrable (fun u : E3 => ∫ v : E3, fStar u * fStar v * G (r • (u - v))) volume := by
      have hdom := (fStar.integrable (μ := volume)).const_mul (C_V * cubeAverage G r)
      have hmeas : AEStronglyMeasurable (fun u : E3 => ∫ v : E3, fStar u * fStar v * G (r • (u - v))) volume := by
        -- Rewrite via integral_sub_left_eq_self: ∫ v, fStar u * fStar v * G (r • (u - v)) = fStar u * ∫ w, fStar (u - w) * G (r • w)
        -- Actually AEStronglyMeasurable of ∫ v, F (u, v) follows from AEStronglyMeasurable.integral_prod_right'!
        have hG_aem : AEStronglyMeasurable G volume := by
          have huniv : (⋃ M : ℕ, cube ((M : ℝ) + 1)) = Set.univ := by
            ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
            exact ⟨Nat.ceil (supNorm x), by change supNorm x ≤ _; linarith [Nat.le_ceil (supNorm x)]⟩
          rw [← Measure.restrict_univ (μ := volume), ← huniv]
          exact aestronglyMeasurable_iUnion_iff.mpr fun M => (hG_memLp M).aestronglyMeasurable
        have hqmp_prod : QuasiMeasurePreserving (fun p : E3 × E3 => r • (p.1 - p.2)) (volume.prod volume) volume :=
          hqmp_smul.comp (Measure.quasiMeasurePreserving_fst.comp
            (MeasureTheory.measurePreserving_sub_prod volume volume).quasiMeasurePreserving)
        have hprod_m : AEStronglyMeasurable (fun p : E3 × E3 => fStar p.1 * fStar p.2 * G (r • (p.1 - p.2)))
            (volume.prod volume) :=
          (((fStar.continuous.comp continuous_fst).mul (fStar.continuous.comp continuous_snd)).aestronglyMeasurable).mul
            (hG_aem.comp_quasiMeasurePreserving hqmp_prod)
        exact hprod_m.integral_prod_right'
      refine hdom.mono' hmeas (Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ Metric.closedBall (0 : E3) K
      · have hnn : 0 ≤ ∫ v : E3, fStar u * fStar v * G (r • (u - v)) :=
          integral_nonneg_of_ae <| by
            filter_upwards [(hqmp_v u).ae hG_nonneg_ae] with v hv
            exact mul_nonneg (mul_nonneg (hf_nn u) (hf_nn v)) hv
        rw [Real.norm_of_nonneg hnn]
        exact (hinner_bounds u hu).2
      · have hf0 : fStar u = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hu (hf_ball hm))
        simp [hf0]
    constructor
    · calc c_V * cubeAverage G r = ∫ u : E3, c_V * cubeAverage G r * fStar u := by
            rw [integral_const_mul, hf_int, mul_one]
        _ ≤ ∫ u : E3, ∫ v : E3, fStar u * fStar v * G (r • (u - v)) := by
            refine integral_mono ((fStar.integrable (μ := volume)).const_mul _) houter_int fun u => ?_
            by_cases hu : u ∈ Metric.closedBall (0 : E3) K
            · exact (hinner_bounds u hu).1
            · have hf0 : fStar u = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hu (hf_ball hm))
              simp [hf0]
    · calc ∫ u : E3, ∫ v : E3, fStar u * fStar v * G (r • (u - v))
          ≤ ∫ u : E3, C_V * cubeAverage G r * fStar u := by
            refine integral_mono houter_int ((fStar.integrable (μ := volume)).const_mul _) fun u => ?_
            by_cases hu : u ∈ Metric.closedBall (0 : E3) K
            · exact (hinner_bounds u hu).2
            · have hf0 : fStar u = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hu (hf_ball hm))
              simp [hf0]
        _ = C_V * cubeAverage G r := by rw [integral_const_mul, hf_int, mul_one]
  -- 7. hupper_power via bubble weak lsc + outer half-shell contraction + dyadic_upper_power
  have hupper_power : ∃ xi C : ℝ, 0 < xi ∧ 0 < C ∧
      ∀ s R : ℝ, 1 ≤ s → s ≤ R →
        cubeAverage G s / cubeAverage G R ≤ C * (R / s) ^ ((3 : ℝ) / 2 - xi) := by
    let B (R : ℝ) : ℝ := ∫ x in cube R, (G x) ^ 2
    obtain ⟨c_comp, _, hc_comp, _, hcomp_ae⟩ := hG_comp
    let c_sh : ℝ := c_comp * min hZ.c_Z (hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2))⁻¹
    have hc_sh_pos : 0 < c_sh := by
      dsimp [c_sh]
      have : 0 < min hZ.c_Z (hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ :=
        lt_min hcZ (by positivity)
      positivity
    let c_B : ℝ := 7 * c_sh ^ 2
    have hcB_pos : 0 < c_B := by dsimp [c_B]; positivity
    -- Upper bound B R ≤ hZ.C_Z * R^3 * (A R)^2 for R ≥ 1 by weak lower semicontinuity
    have hB_up : ∀ R : ℝ, 1 ≤ R → B R ≤ hZ.C_Z * R ^ 3 * (cubeAverage G R) ^ 2 := by
      intro R hR
      let M : ℕ := Nat.ceil R
      have hRM : R ≤ (M : ℝ) + 1 := by linarith [Nat.le_ceil R]
      have hsub : cube R ⊆ cube ((M : ℝ) + 1) := fun x hx => le_trans hx hRM
      let ψ : E3 → ℝ := (cube R).indicator G
      have hψ_mem : MemLp ψ 2 (volume.restrict (cube ((M : ℝ) + 1))) :=
        (hG_memLp M).indicator (Analysis3D.cube_measurableSet R).nullMeasurableSet
      have ht := hweak_Ga M ψ hψ_mem
      have hlhs : ∀ j, ∫ x in cube ((M : ℝ) + 1), S.G_a_cell (n_seq j) x * ψ x =
          ∫ x in cube R, S.G_a_cell (n_seq j) x * G x := fun j => by
        have hmul : (fun x => S.G_a_cell (n_seq j) x * ψ x) = (cube R).indicator (fun x => S.G_a_cell (n_seq j) x * G x) := by
          funext x; dsimp [ψ]; by_cases hx : x ∈ cube R <;> simp [hx]
        rw [hmul, setIntegral_indicator (Analysis3D.cube_measurableSet R), Set.inter_eq_right.mpr hsub]
      have hrhs : ∫ x in cube ((M : ℝ) + 1), G x * ψ x = B R := by
        have hmul : (fun x => G x * ψ x) = (cube R).indicator (fun x => (G x) ^ 2) := by
          funext x; dsimp [ψ]; by_cases hx : x ∈ cube R <;> simp [hx, sq]
        rw [hmul, setIntegral_indicator (Analysis3D.cube_measurableSet R), Set.inter_eq_right.mpr hsub]
      simp_rw [hlhs, hrhs] at ht
      -- By Cauchy-Schwarz on cube R: (∫_{Q_R} G_a * G)^2 ≤ (∫_{Q_R} G_a^2) * B R
      have hsq_tend := ht.pow 2
      have hbub_tend : Tendsto (fun j => hZ.C_Z * R ^ 3 * (S.A_a (n_seq j) R) ^ 2 * B R)
          atTop (𝓝 (hZ.C_Z * R ^ 3 * (cubeAverage G R) ^ 2 * B R)) :=
        (((hA_tend R (by linarith)).pow 2).const_mul (hZ.C_Z * R ^ 3)).mul_const (B R)
      have hsq_le : (B R) ^ 2 ≤ hZ.C_Z * R ^ 3 * (cubeAverage G R) ^ 2 * B R := by
        refine le_of_tendsto_of_tendsto hsq_tend hbub_tend (Eventually.of_forall fun j => ?_)
        have hGa_mem : MemLp (S.G_a_cell (n_seq j)) 2 (volume.restrict (cube R)) :=
          G_a_cell_memLp_cube S (n_seq j) R
        have hG_mem : MemLp G 2 (volume.restrict (cube R)) :=
          (hG_memLp M).mono_measure (Measure.restrict_mono hsub le_rfl)
        -- Cauchy-Schwarz via L2 inner product on volume.restrict (cube R)
        have hcs : |∫ x in cube R, S.G_a_cell (n_seq j) x * G x| ≤
            Real.sqrt (∫ x in cube R, (S.G_a_cell (n_seq j) x) ^ 2) * Real.sqrt (B R) := by
          have h1 := abs_real_inner_le_norm (hGa_mem.toLp _) (hG_mem.toLp _)
          have hinner_eq : inner ℝ (hGa_mem.toLp (S.G_a_cell (n_seq j))) (hG_mem.toLp G) =
              ∫ x in cube R, S.G_a_cell (n_seq j) x * G x := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hGa_mem.coeFn_toLp, hG_mem.coeFn_toLp] with x h1x h2x
            rw [h1x, h2x, RCLike.inner_apply, conj_trivial, mul_comm]
          have hnorm1 : ‖hGa_mem.toLp (S.G_a_cell (n_seq j))‖ =
              Real.sqrt (∫ x in cube R, (S.G_a_cell (n_seq j) x) ^ 2) := by
            have hsq1 : ‖hGa_mem.toLp (S.G_a_cell (n_seq j))‖ ^ 2 = ∫ x in cube R, (S.G_a_cell (n_seq j) x) ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hGa_mem.coeFn_toLp] with x h1x
              rw [h1x, RCLike.inner_apply, conj_trivial, sq]
            rw [← hsq1, Real.sqrt_sq (norm_nonneg _)]
          have hnorm2 : ‖hG_mem.toLp G‖ = Real.sqrt (B R) := by
            have hsq2 : ‖hG_mem.toLp G‖ ^ 2 = B R := by
              rw [← real_inner_self_eq_norm_sq, L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hG_mem.coeFn_toLp] with x h2x
              rw [h2x, RCLike.inner_apply, conj_trivial, sq]
            rw [← hsq2, Real.sqrt_sq (norm_nonneg _)]
          rwa [hinner_eq, hnorm1, hnorm2] at h1
        have hsq_cs : (∫ x in cube R, S.G_a_cell (n_seq j) x * G x) ^ 2 ≤
            (∫ x in cube R, (S.G_a_cell (n_seq j) x) ^ 2) * B R := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
          rw [sq_abs, mul_pow, Real.sq_sqrt (setIntegral_nonneg (Analysis3D.cube_measurableSet R) fun _ _ => sq_nonneg _),
            Real.sq_sqrt (setIntegral_nonneg (Analysis3D.cube_measurableSet R) fun _ _ => sq_nonneg _)] at h1
          exact h1
        have hbub := hZ.bubble (n_seq j) (hn_pos j) R hR
        have hlam : 0 ≤ (12 * S.lam)⁻¹ := inv_nonneg.mpr (by linarith [S.hlam])
        have hBnn : 0 ≤ B R := setIntegral_nonneg (Analysis3D.cube_measurableSet R) fun _ _ => sq_nonneg _
        exact hsq_cs.trans (mul_le_mul_of_nonneg_right (by linarith) hBnn)
      have hBnn : 0 ≤ B R := setIntegral_nonneg (Analysis3D.cube_measurableSet R) fun _ _ => sq_nonneg _
      rcases eq_or_lt_of_le hBnn with hB0 | hBpos
      · rw [← hB0]; positivity
      · nlinarith
    -- Outer half-shell lower bound: ∫_{Q_R \ Q_{R/2}} G^2 ≥ c_B * R^3 * (A R)^2 for R ≥ 1
    have hshell_lo : ∀ R : ℝ, 1 ≤ R →
        c_B * R ^ 3 * (cubeAverage G R) ^ 2 ≤ ∫ x in cube R \ cube (R / 2), (G x) ^ 2 := by
      intro R hR
      have hRpos : 0 < R := by linarith
      let S_out : Set E3 := cube R \ cube (R / 2)
      have hS_meas : MeasurableSet S_out :=
        (Analysis3D.cube_measurableSet R).diff (Analysis3D.cube_measurableSet (R / 2))
      have hS_vol : volume S_out = ENNReal.ofReal (7 * R ^ 3) := by
        have hsub : cube (R / 2) ⊆ cube R := fun x hx => by
          change supNorm x ≤ R; change supNorm x ≤ R / 2 at hx; linarith
        rw [measure_sdiff hsub (Analysis3D.cube_measurableSet (R / 2)).nullMeasurableSet
          (by rw [Analysis3D.cube_volume (by linarith)]; exact ENNReal.ofReal_lt_top.ne),
          Analysis3D.cube_volume hRpos.le, Analysis3D.cube_volume (by linarith),
          ← ENNReal.ofReal_sub _ (by positivity)]
        congr 1; ring
      have hS_fin : volume S_out ≠ ⊤ := by rw [hS_vol]; exact ENNReal.ofReal_lt_top.ne
      let M : ℕ := Nat.ceil R
      have hG2_int : IntegrableOn (fun x => (G x) ^ 2) S_out volume :=
        ((hG_memLp M).integrable_sq).mono_measure
          (Measure.restrict_mono (Set.sdiff_subset.trans fun x hx => by
            change supNorm x ≤ (M : ℝ) + 1; change supNorm x ≤ R at hx
            linarith [Nat.le_ceil R]) le_rfl)
      have hae_out : ∀ᵐ x ∂(volume.restrict S_out), (c_sh * cubeAverage G R) ^ 2 ≤ (G x) ^ 2 := by
        filter_upwards [ae_restrict_of_ae hcomp_ae, ae_restrict_mem hS_meas] with x hx hxS
        have hsup_hi : supNorm x ≤ R := hxS.1
        have hsup_lo : R / 2 < supNorm x := by
          by_contra hle; push Not at hle; exact hxS.2 hle
        have hnx_lo : R / 2 < ‖x‖ := lt_of_lt_of_le hsup_lo (Analysis3D.supNorm_le_norm x)
        have hsq3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hnx_hi : ‖x‖ ≤ 2 * R := by
          calc ‖x‖ ≤ Real.sqrt 3 * supNorm x := Analysis3D.norm_le_sqrt_three_mul_supNorm x
            _ ≤ 2 * R := mul_le_mul hsq3 hsup_hi (by linarith) (by norm_num)
        have hnx_pos : 0 < ‖x‖ := by linarith
        have hAnx_ge : min hZ.c_Z (hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * cubeAverage G R ≤
            cubeAverage G ‖x‖ := by
          rcases le_total ‖x‖ R with hle | hge
          · have hrg := (hrough ‖x‖ R hnx_pos hle).1
            have h1 := (le_div_iff₀ (hA_pos R hRpos)).mp hrg
            have h2 : 1 ≤ R / ‖x‖ := (one_le_div hnx_pos).mpr hle
            have h3 : hZ.c_Z * cubeAverage G R ≤ cubeAverage G ‖x‖ :=
              ((show hZ.c_Z * cubeAverage G R = hZ.c_Z * 1 * cubeAverage G R by ring) ▸
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hcZ.le)
                  (hA_pos R hRpos).le).trans h1
            exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hA_pos R hRpos).le).trans h3
          · have hrg := (hrough R ‖x‖ hRpos hge).2
            have h1 := (div_le_iff₀ (hA_pos ‖x‖ hnx_pos)).mp hrg
            have hrat : ‖x‖ / R ≤ 2 := (div_le_iff₀ hRpos).mpr hnx_hi
            have hpow : (‖x‖ / R) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hrat (by norm_num)
            have h2 : cubeAverage G R ≤ hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2) * cubeAverage G ‖x‖ :=
              h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCZ.le)
                (hA_pos ‖x‖ hnx_pos).le)
            have h3 : (hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * cubeAverage G R ≤ cubeAverage G ‖x‖ := by
              rw [inv_mul_le_iff₀ (by positivity)]; exact h2
            exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hA_pos R hRpos).le).trans h3
        have hG_lo : c_sh * cubeAverage G R ≤ G x := by
          calc c_sh * cubeAverage G R
              = c_comp * (min hZ.c_Z (hZ.C_Z * (2 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * cubeAverage G R) := by
                dsimp [c_sh]; ring
            _ ≤ c_comp * cubeAverage G ‖x‖ := mul_le_mul_of_nonneg_left hAnx_ge hc_comp.le
            _ ≤ G x := hx.1
        exact pow_le_pow_left₀ (mul_nonneg hc_sh_pos.le (hA_pos R hRpos).le) hG_lo 2
      have hconst : ∫ _x in S_out, (c_sh * cubeAverage G R) ^ 2 = c_B * R ^ 3 * (cubeAverage G R) ^ 2 := by
        rw [setIntegral_const, Measure.real_def, hS_vol, ENNReal.toReal_ofReal (by positivity),
          smul_eq_mul]
        dsimp [c_B]; ring
      rw [← hconst]
      exact integral_mono_ae (integrableOn_const hS_fin) hG2_int hae_out
    -- B(R/2) + ∫_{Q_R \ Q_{R/2}} G^2 = B(R)
    have hB_split : ∀ R : ℝ, 1 ≤ R →
        B (R / 2) + ∫ x in cube R \ cube (R / 2), (G x) ^ 2 = B R := by
      intro R hR
      let M : ℕ := Nat.ceil R
      have hG2_int : IntegrableOn (fun x => (G x) ^ 2) (cube R) volume :=
        ((hG_memLp M).integrable_sq).mono_measure
          (Measure.restrict_mono (fun x hx => by
            change supNorm x ≤ (M : ℝ) + 1; change supNorm x ≤ R at hx
            linarith [Nat.le_ceil R]) le_rfl)
      have hsub : cube (R / 2) ⊆ cube R := fun x hx => by
        change supNorm x ≤ R; change supNorm x ≤ R / 2 at hx; linarith
      have hunion : cube (R / 2) ∪ (cube R \ cube (R / 2)) = cube R := Set.union_sdiff_cancel hsub
      have hdisj : Disjoint (cube (R / 2)) (cube R \ cube (R / 2)) := disjoint_sdiff_self_right
      dsimp only [B]
      rw [← setIntegral_union hdisj
        ((Analysis3D.cube_measurableSet R).diff (Analysis3D.cube_measurableSet (R / 2)))
        (hG2_int.mono_set hsub) (hG2_int.mono_set Set.sdiff_subset), hunion]
    have hB_comp : ∀ R : ℝ, 1 ≤ R →
        c_B * R ^ 3 * (cubeAverage G R) ^ 2 ≤ B R ∧ B R ≤ hZ.C_Z * R ^ 3 * (cubeAverage G R) ^ 2 := by
      intro R hR
      refine ⟨?_, hB_up R hR⟩
      have hnn : 0 ≤ B (R / 2) :=
        setIntegral_nonneg (Analysis3D.cube_measurableSet _) fun _ _ => sq_nonneg _
      linarith [hshell_lo R hR, hB_split R hR]
    let c_cont : ℝ := min (1 / 2 : ℝ) (c_B / hZ.C_Z)
    have hc_cont0 : 0 < c_cont := lt_min (by norm_num) (div_pos hcB_pos hCZ)
    have hc_cont1 : c_cont < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hB_contract : ∀ R : ℝ, 2 ≤ R → B (R / 2) ≤ (1 - c_cont) * B R := by
      intro R hR2
      have hR1 : 1 ≤ R := by linarith
      have h1 := hB_split R hR1
      have h2 := hshell_lo R hR1
      have h3 := hB_up R hR1
      have h4 : c_cont * B R ≤ c_B * R ^ 3 * (cubeAverage G R) ^ 2 := by
        have hcc : c_cont ≤ c_B / hZ.C_Z := min_le_right _ _
        have hBnn : 0 ≤ B R := setIntegral_nonneg (Analysis3D.cube_measurableSet _) fun _ _ => sq_nonneg _
        calc c_cont * B R ≤ (c_B / hZ.C_Z) * B R := mul_le_mul_of_nonneg_right hcc hBnn
          _ ≤ (c_B / hZ.C_Z) * (hZ.C_Z * R ^ 3 * (cubeAverage G R) ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = c_B * R ^ 3 * (cubeAverage G R) ^ 2 := by field_simp
      linarith
    exact dyadic_upper_power hcB_pos hCZ hc_cont0 hc_cont1 hCZ
      (fun R hR => hA_pos R (by linarith)) hB_comp hB_contract
      (fun s R hs hsR => (hrough s R (by linarith) hsR).2)
  exact ⟨hA_pos, hG_nonneg_ae, hA_short, hrough, hG_comp, hV_comp, hupper_power⟩

/-! ### Block 5: Extension from compact support to all `RealTest` (`SchwartzMap E3 ℝ`) -/

def stdBump12 : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩

def stdBump12Test : RealTest :=
  stdBump12.hasCompactSupport.toSchwartzMap (stdBump12.contDiff (n := (⊤ : ℕ∞)))

def cutTest (m : ℕ) (f : RealTest) : RealTest :=
  SchwartzMap.smulLeftCLM ℝ (fun x : E3 => stdBump12Test ((((m : ℝ) + 1)⁻¹) • x)) f

lemma cutTest_apply (m : ℕ) (f : RealTest) (x : E3) :
    cutTest m f x = (stdBump12 : E3 → ℝ) ((((m : ℝ) + 1)⁻¹) • x) * f x := by
  have hne : (((m : ℝ) + 1)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
  have hcs : HasCompactSupport (fun y : E3 => (stdBump12 : E3 → ℝ) ((((m : ℝ) + 1)⁻¹) • y)) :=
    stdBump12.hasCompactSupport.comp_smul hne
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : E3 => (stdBump12 : E3 → ℝ) ((((m : ℝ) + 1)⁻¹) • y)) :=
    (stdBump12.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const_smul _)
  have htg : Function.HasTemperateGrowth (fun y : E3 => stdBump12Test ((((m : ℝ) + 1)⁻¹) • y)) :=
    hcs.hasTemperateGrowth hcd
  unfold cutTest
  rw [SchwartzMap.smulLeftCLM_apply_apply htg]
  rfl

lemma cutTest_hasCompactSupport (m : ℕ) (f : RealTest) :
    HasCompactSupport (cutTest m f : E3 → ℝ) := by
  have hne : (((m : ℝ) + 1)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
  have hcs : HasCompactSupport (fun y : E3 => (stdBump12 : E3 → ℝ) ((((m : ℝ) + 1)⁻¹) • y)) :=
    stdBump12.hasCompactSupport.comp_smul hne
  have heq : (cutTest m f : E3 → ℝ) = fun x => (stdBump12 : E3 → ℝ) ((((m : ℝ) + 1)⁻¹) • x) * f x :=
    funext (cutTest_apply m f)
  rw [heq]
  exact hcs.mul_right

lemma cutTest_tsupport_subset (m : ℕ) (f : RealTest) :
    tsupport (cutTest m f : E3 → ℝ) ⊆ Metric.closedBall (0 : E3) (2 * ((m : ℝ) + 1)) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Function.mem_support, cutTest_apply] at hx
  have hb : (stdBump12 : E3 → ℝ) ((((m : ℝ) + 1)⁻¹) • x) ≠ 0 := left_ne_zero_of_mul hx
  have hmem : ((((m : ℝ) + 1)⁻¹) • x) ∈ Metric.closedBall (0 : E3) 2 := by
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    exact hb (stdBump12.zero_of_le_dist (by simpa [stdBump12, dist_zero_right] using hnot.le))
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))] at hmem
  rw [Metric.mem_closedBall, dist_zero_right]
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have := mul_le_mul_of_nonneg_left hmem hpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm ((m : ℝ) + 1) 2] at this

lemma cutTest_eq_self_of_norm_le {m : ℕ} {f : RealTest} {x : E3}
    (hx : ‖x‖ ≤ (m : ℝ) + 1) : cutTest m f x = f x := by
  rw [cutTest_apply]
  have hmem : ((((m : ℝ) + 1)⁻¹) • x) ∈ Metric.closedBall (0 : E3) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact hx
  rw [stdBump12.one_of_mem_closedBall hmem, one_mul]

lemma cutTest_tendsto (f : RealTest) :
    Tendsto (fun m : ℕ => cutTest m f) atTop (𝓝 f) := by
  have hb0 : stdBump12Test 0 = 1 := stdBump12.eventuallyEq_one.eq_of_nhds
  have hlim : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact (SchwartzMap.tendsto_smulLeftCLM_comp_smul f hb0).comp hlim

/-- Global `L¹ + L²` covariance majorant for `G`, yielding `Integrable` of `f x * h y * G (x - y)`
on `E3 × E3` for ALL `f, h : RealTest`. -/
private lemma G_bilinear_L1L2_bound
    {G : E3 → ℝ}
    (hG_loc : LocallyIntegrable G volume)
    (hG_nn : ∀ᵐ z : E3 ∂volume, 0 ≤ G z)
    (hA_short : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 → c * r⁻¹ ≤ cubeAverage G r ∧ cubeAverage G r ≤ C * r⁻¹)
    (hrough : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ s R : ℝ, 0 < s → s ≤ R →
        c * (R / s) ≤ cubeAverage G s / cubeAverage G R ∧
        cubeAverage G s / cubeAverage G R ≤ C * (R / s) ^ ((3 : ℝ) / 2))
    (hG_comp : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᵐ x : E3 ∂volume, c * cubeAverage G ‖x‖ ≤ G x ∧ G x ≤ C * cubeAverage G ‖x‖) :
    ∃ K_far I_near : ℝ, 0 ≤ K_far ∧ 0 ≤ I_near ∧
      ∀ f h : RealTest,
        Integrable (fun p : E3 × E3 => f p.1 * h p.2 * G (p.1 - p.2)) (volume.prod volume) ∧
        Integrable (fun p : E3 × E3 => |f p.1| * |h p.2| * G (p.1 - p.2)) (volume.prod volume) ∧
        ∫ x : E3, ∫ y : E3, |f x| * |h y| * G (x - y) ≤
          K_far * (∫ x : E3, |f x|) * (∫ y : E3, |h y|) +
            (I_near / 2) * ((∫ x : E3, (f x) ^ 2) + (∫ y : E3, (h y) ^ 2)) := by
  obtain ⟨c_sh, C_sh, hc_sh, hC_sh, hAsh⟩ := hA_short
  obtain ⟨c_r, _, hc_r, _, hrg⟩ := hrough
  obtain ⟨_, C_cp, _, hC_cp, hcomp⟩ := hG_comp
  have hA1_le : cubeAverage G 1 ≤ C_sh := by simpa using (hAsh 1 zero_lt_one le_rfl).2
  have hA1_pos : 0 < cubeAverage G 1 :=
    lt_of_lt_of_le (by simpa using hc_sh) (hAsh 1 zero_lt_one le_rfl).1
  let K_far : ℝ := C_cp * (C_sh / c_r)
  let G_near (z : E3) : ℝ :=
    (Metric.closedBall (0 : E3) 1).indicator (fun w : E3 => C_cp * C_sh * ‖w‖ ^ (-1 : ℝ)) z
  have hGnear_int : Integrable G_near volume := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact (Analysis3D.integrableOn_norm_rpow_closedBall (p := 1) (R := 1)
      zero_le_one (by norm_num) zero_lt_one).const_mul (C_cp * C_sh)
  have hGnear_nn : ∀ z : E3, 0 ≤ G_near z := fun z =>
    Set.indicator_nonneg (fun w _ => by positivity) z
  let I_near : ℝ := ∫ z : E3, G_near z
  have hKfar_nn : 0 ≤ K_far := by dsimp [K_far]; positivity
  have hInear_nn : 0 ≤ I_near := integral_nonneg hGnear_nn
  -- Pointwise a.e. majorant: G z ≤ K_far + G_near z
  have hG_maj : ∀ᵐ z : E3 ∂volume, 0 ≤ G z ∧ G z ≤ K_far + G_near z := by
    have hne0 : ∀ᵐ z : E3 ∂volume, z ≠ (0 : E3) :=
      ae_iff.mpr (by simpa using measure_singleton (0 : E3))
    filter_upwards [hG_nn, hcomp, hne0] with z hznn hzcp hzn0
    refine ⟨hznn, ?_⟩
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hzn0
    by_cases hz1 : ‖z‖ ≤ 1
    · have hmem : z ∈ Metric.closedBall (0 : E3) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hz1
      have hAz := (hAsh ‖z‖ hnz hz1).2
      have hGn : G_near z = C_cp * C_sh * ‖z‖⁻¹ := by
        dsimp [G_near]; rw [Set.indicator_of_mem hmem, Real.rpow_neg_one]
      have h1 : G z ≤ C_cp * (C_sh * ‖z‖⁻¹) := hzcp.2.trans (mul_le_mul_of_nonneg_left hAz hC_cp.le)
      linarith
    · push Not at hz1
      have hrg1 := (hrg 1 ‖z‖ zero_lt_one hz1.le).1
      rw [div_one] at hrg1
      have hAz_pos : 0 < cubeAverage G ‖z‖ := by
        -- From hG_comp and hznn? Better: hrg1 says c_r * ‖z‖ ≤ A 1 / A ‖z‖, so A ‖z‖ ≠ 0; actually c_r * ‖z‖ > 0 and A 1 > 0
        by_contra hle; push Not at hle
        have hdiv : cubeAverage G 1 / cubeAverage G ‖z‖ ≤ 0 := div_nonpos_of_nonneg_of_nonpos hA1_pos.le hle
        have hpos : 0 < c_r * ‖z‖ := by positivity
        linarith
      have h1 := (le_div_iff₀ hAz_pos).mp hrg1
      have h2 : c_r * cubeAverage G ‖z‖ ≤ C_sh := by
        have hle' : c_r * cubeAverage G ‖z‖ ≤ c_r * ‖z‖ * cubeAverage G ‖z‖ :=
          (show c_r * cubeAverage G ‖z‖ = c_r * 1 * cubeAverage G ‖z‖ by ring) ▸
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz1.le hc_r.le) hAz_pos.le
        exact (hle'.trans h1).trans hA1_le
      have h3 : cubeAverage G ‖z‖ ≤ C_sh / c_r := (le_div_iff₀' hc_r).mpr h2
      have h4 : G z ≤ K_far := hzcp.2.trans (mul_le_mul_of_nonneg_left h3 hC_cp.le)
      linarith [hGnear_nn z]
  refine ⟨K_far, I_near, hKfar_nn, hInear_nn, fun f h => ?_⟩
  have hf_L1 : Integrable (fun x : E3 => |f x|) volume := (f.integrable (μ := volume)).abs
  have hh_L1 : Integrable (fun y : E3 => |h y|) volume := (h.integrable (μ := volume)).abs
  have hf_L2 : Integrable (fun x : E3 => (f x) ^ 2) volume := by
    refine (hf_L1.const_mul (SchwartzMap.seminorm ℝ 0 0 f)).mono'
      (f.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq, ← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_right (realTest_abs_le f x) (abs_nonneg _)
  have hh_L2 : Integrable (fun y : E3 => (h y) ^ 2) volume := by
    refine (hh_L1.const_mul (SchwartzMap.seminorm ℝ 0 0 h)).mono'
      (h.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq, ← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_right (realTest_abs_le h y) (abs_nonneg _)
  -- Three integrable majorant terms on E3 × E3
  have hterm1 : Integrable (fun p : E3 × E3 => K_far * |f p.1| * |h p.2|) (volume.prod volume) := by
    have := (hf_L1.const_mul K_far).mul_prod hh_L1
    exact this
  have hmp_sub : MeasurePreserving (fun p : E3 × E3 => (p.1, p.1 - p.2))
      (volume.prod volume) (volume.prod volume) := by
    -- (x, y) ↦ (x, x - y) is MeasurePreserving (via swap + sub_prod + neg? Or directly!)
    have h1 := MeasureTheory.measurePreserving_sub_prod (volume : Measure E3) (volume : Measure E3)
    -- Wait: (x, y) ↦ (x - y, y) is sub_prod; we want (x, y) ↦ (x, x - y)
    -- Check: (x, y) ↦ (y, x) ↦ (y - x, x) ↦ (-(y - x), x) ↦ (x, x - y)!
    have hswap := Measure.measurePreserving_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3))
    have hneg : MeasurePreserving (fun p : E3 × E3 => (-p.1, p.2)) (volume.prod volume) (volume.prod volume) :=
      (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
    have hcomp := ((hswap.comp hneg).comp h1).comp hswap
    have heq : (((Prod.swap ∘ (fun p : E3 × E3 => (-p.1, p.2))) ∘
        (fun p : E3 × E3 => (p.1 - p.2, p.2))) ∘ Prod.swap) =
        fun p : E3 × E3 => (p.1, p.1 - p.2) := by
      funext ⟨x, y⟩; simp [Function.comp_apply]
    rwa [heq] at hcomp
  have hterm2 : Integrable (fun p : E3 × E3 => (f p.1) ^ 2 * G_near (p.1 - p.2)) (volume.prod volume) := by
    have hprod := hf_L2.mul_prod hGnear_int
    exact hmp_sub.integrable_comp_of_integrable hprod
  have hmp_sub2 : MeasurePreserving (fun p : E3 × E3 => (p.2, p.1 - p.2))
      (volume.prod volume) (volume.prod volume) := by
    have h1 := MeasureTheory.measurePreserving_sub_prod (volume : Measure E3) (volume : Measure E3)
    have hswap := Measure.measurePreserving_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3))
    have hcomp := hswap.comp h1
    have heq : (Prod.swap ∘ fun p : E3 × E3 => (p.1 - p.2, p.2)) = fun p : E3 × E3 => (p.2, p.1 - p.2) := by
      funext ⟨x, y⟩; rfl
    rwa [heq] at hcomp
  have hterm3 : Integrable (fun p : E3 × E3 => (h p.2) ^ 2 * G_near (p.1 - p.2)) (volume.prod volume) := by
    have hprod := hh_L2.mul_prod hGnear_int
    exact hmp_sub2.integrable_comp_of_integrable hprod
  have hdom_int : Integrable (fun p : E3 × E3 =>
      K_far * |f p.1| * |h p.2| + (1 / 2 : ℝ) * ((f p.1) ^ 2 * G_near (p.1 - p.2) +
        (h p.2) ^ 2 * G_near (p.1 - p.2))) (volume.prod volume) :=
    hterm1.add ((hterm2.add hterm3).const_mul (1 / 2 : ℝ))
  have hqmp_diff : QuasiMeasurePreserving (fun p : E3 × E3 => p.1 - p.2) (volume.prod volume) volume :=
    Measure.quasiMeasurePreserving_fst.comp
      (MeasureTheory.measurePreserving_sub_prod volume volume).quasiMeasurePreserving
  have hG_aem : AEStronglyMeasurable (fun p : E3 × E3 => G (p.1 - p.2)) (volume.prod volume) :=
    hG_loc.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_diff
  have hpt_maj : ∀ᵐ p : E3 × E3 ∂(volume.prod volume),
      |f p.1| * |h p.2| * G (p.1 - p.2) ≤
      K_far * |f p.1| * |h p.2| + (1 / 2 : ℝ) * ((f p.1) ^ 2 * G_near (p.1 - p.2) +
        (h p.2) ^ 2 * G_near (p.1 - p.2)) := by
    filter_upwards [hqmp_diff.ae hG_maj] with p ⟨_, hGp⟩
    have hfh : 0 ≤ |f p.1| * |h p.2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have ham : |f p.1| * |h p.2| ≤ (1 / 2 : ℝ) * ((f p.1) ^ 2 + (h p.2) ^ 2) := by
      have : 0 ≤ (|f p.1| - |h p.2|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (f p.1), sq_abs (h p.2)]
    calc |f p.1| * |h p.2| * G (p.1 - p.2)
        ≤ |f p.1| * |h p.2| * (K_far + G_near (p.1 - p.2)) := mul_le_mul_of_nonneg_left hGp hfh
      _ = K_far * |f p.1| * |h p.2| + |f p.1| * |h p.2| * G_near (p.1 - p.2) := by ring
      _ ≤ K_far * |f p.1| * |h p.2| +
            (1 / 2 : ℝ) * ((f p.1) ^ 2 + (h p.2) ^ 2) * G_near (p.1 - p.2) := by
          gcongr
          exact hGnear_nn _
      _ = K_far * |f p.1| * |h p.2| + (1 / 2 : ℝ) * ((f p.1) ^ 2 * G_near (p.1 - p.2) +
            (h p.2) ^ 2 * G_near (p.1 - p.2)) := by ring
  have habs_int : Integrable (fun p : E3 × E3 => |f p.1| * |h p.2| * G (p.1 - p.2)) (volume.prod volume) := by
    refine hdom_int.mono'
      ((((f.continuous.comp continuous_fst).abs.mul (h.continuous.comp continuous_snd).abs).aestronglyMeasurable).mul
        hG_aem) ?_
    filter_upwards [hpt_maj, hqmp_diff.ae hG_nn] with p hp hGnn
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hGnn)]
    exact hp
  have hraw_int : Integrable (fun p : E3 × E3 => f p.1 * h p.2 * G (p.1 - p.2)) (volume.prod volume) := by
    refine habs_int.mono'
      ((((f.continuous.comp continuous_fst).mul (h.continuous.comp continuous_snd)).aestronglyMeasurable).mul
        hG_aem) ?_
    filter_upwards [hqmp_diff.ae hG_nn] with p hGnn
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hGnn]
  refine ⟨hraw_int, habs_int, ?_⟩
  rw [← integral_prod _ habs_int]
  have hle := integral_mono_ae habs_int hdom_int hpt_maj
  have hdom_eval :
      ∫ p : E3 × E3, (K_far * |f p.1| * |h p.2| + (1 / 2 : ℝ) * ((f p.1) ^ 2 * G_near (p.1 - p.2) +
        (h p.2) ^ 2 * G_near (p.1 - p.2))) ∂(volume.prod volume) =
      K_far * (∫ x : E3, |f x|) * (∫ y : E3, |h y|) +
        (I_near / 2) * ((∫ x : E3, (f x) ^ 2) + (∫ y : E3, (h y) ^ 2)) := by
    have h23 : Integrable (fun p : E3 × E3 => (1 / 2 : ℝ) * ((f p.1) ^ 2 * G_near (p.1 - p.2) +
        (h p.2) ^ 2 * G_near (p.1 - p.2))) (volume.prod volume) :=
      (hterm2.add hterm3).const_mul (1 / 2 : ℝ)
    rw [integral_add hterm1 h23, integral_const_mul, integral_add hterm2 hterm3]
    have h1 : ∫ p : E3 × E3, K_far * |f p.1| * |h p.2| ∂(volume.prod volume) =
        K_far * (∫ x : E3, |f x|) * (∫ y : E3, |h y|) := by
      rw [integral_prod_mul (f := fun x => K_far * |f x|) (g := fun y => |h y|), integral_const_mul]
    have h2 : ∫ p : E3 × E3, (f p.1) ^ 2 * G_near (p.1 - p.2) ∂(volume.prod volume) =
        (∫ x : E3, (f x) ^ 2) * I_near := by
      rw [integral_prod _ hterm2]
      have hinner : ∀ x : E3, ∫ y : E3, (f x) ^ 2 * G_near (x - y) = (f x) ^ 2 * I_near := fun x => by
        rw [integral_const_mul, integral_sub_left_eq_self G_near volume x]
      simp_rw [hinner, integral_mul_const]
    have h3 : ∫ p : E3 × E3, (h p.2) ^ 2 * G_near (p.1 - p.2) ∂(volume.prod volume) =
        (∫ y : E3, (h y) ^ 2) * I_near := by
      rw [integral_prod_symm _ hterm3]
      have hinner : ∀ y : E3, ∫ x : E3, (h y) ^ 2 * G_near (x - y) = (h y) ^ 2 * I_near := fun y => by
        rw [integral_const_mul, integral_sub_right_eq_self G_near y]
      simp_rw [hinner, integral_mul_const]
    rw [h1, h2, h3]; ring
  linarith

/-- Helper: telescoping shell `L^{2p}` convergence `cutTest m f → f` in `L^{2p}(S.criticalLaw)`
for ALL `f : RealTest` and `p ≥ 1`. -/
private lemma cutTest_L2p_converge
    {S : Phi4Setup} {G : E3 → ℝ} {K_far I_near : ℝ}
    (hKfar : 0 ≤ K_far) (hInear : 0 ≤ I_near)
    (hbil : ∀ f h : RealTest,
      Integrable (fun p : E3 × E3 => f p.1 * h p.2 * G (p.1 - p.2)) (volume.prod volume) ∧
      Integrable (fun p : E3 × E3 => |f p.1| * |h p.2| * G (p.1 - p.2)) (volume.prod volume) ∧
      ∫ x : E3, ∫ y : E3, |f x| * |h y| * G (x - y) ≤
        K_far * (∫ x : E3, |f x|) * (∫ y : E3, |h y|) +
          (I_near / 2) * ((∫ x : E3, (f x) ^ 2) + (∫ y : E3, (h y) ^ 2)))
    (hrep_comp : ∀ f h : RealTest, HasCompactSupport (f : E3 → ℝ) → HasCompactSupport (h : E3 → ℝ) →
      fieldCov S.criticalLaw f h = ∫ x : E3, ∫ y : E3, f x * h y * G (x - y))
    (hmem_comp : ∀ (p : ℕ) (f : RealTest), HasCompactSupport (f : E3 → ℝ) →
      Integrable (fun ξ : TemperedField => (ξ f) ^ (2 * p)) S.criticalLaw.toMeasure)
    (hwick_comp : ∀ (p : ℕ) (f : RealTest), HasCompactSupport (f : E3 → ℝ) → (∀ x : E3, 0 ≤ f x) →
      ∫ ξ : TemperedField, (ξ f) ^ (2 * p) ∂S.criticalLaw.toMeasure ≤
        (Nat.doubleFactorial (2 * p - 1) : ℝ) * (fieldVar S.criticalLaw f) ^ p)
    (p : ℕ) (hp : 1 ≤ p) (f : RealTest) :
    MemLp (fun ξ : TemperedField => ξ f) ((2 * p : ℕ) : ENNReal) S.criticalLaw.toMeasure ∧
    Tendsto (fun m : ℕ => ∫ ξ : TemperedField, (ξ f - ξ (cutTest m f)) ^ (2 * p)
      ∂S.criticalLaw.toMeasure) atTop (𝓝 0) := by
  set μ := S.criticalLaw.toMeasure
  let q : ENNReal := ((2 * p : ℕ) : ENNReal)
  have h2p_pos : (0 : ℝ) < (2 * p : ℕ) := by positivity
  have h2p_ne0 : q ≠ 0 := by dsimp [q]; exact_mod_cast (by omega : 2 * p ≠ 0)
  have h2p_neTop : q ≠ ⊤ := ENNReal.natCast_ne_top _
  have h1le : (1 : ENNReal) ≤ q := by dsimp [q]; exact_mod_cast (by omega : 1 ≤ 2 * p)
  have h2p_toReal : q.toReal = ((2 * p : ℕ) : ℝ) := by dsimp [q]; simp
  let S₁₀ : ℝ := SchwartzMap.seminorm ℝ 10 0 f
  have hS₁₀ : 0 ≤ S₁₀ := apply_nonneg _ _
  let C_vol : ℝ := (Real.pi * 4 / 3) * 125
  have hCvol : 0 < C_vol := by dsimp [C_vol]; positivity
  let C_var : ℝ := K_far * (4 * S₁₀ * C_vol) ^ 2 + I_near * ((4 * S₁₀) ^ 2 * C_vol)
  have hCvar : 0 ≤ C_var := by dsimp [C_var]; positivity
  let C_p : ℝ := ((Nat.doubleFactorial (2 * p - 1) : ℝ) * C_var ^ p) ^ (((2 * p : ℕ) : ℝ)⁻¹)
  have hCp_nn : 0 ≤ C_p := Real.rpow_nonneg (by positivity) _
  -- Bound on a single telescoping shell δ_j = cutTest (j + 1) f - cutTest j f
  have hshell_eLp : ∀ j : ℕ,
      eLpNorm (fun ξ : TemperedField => ξ (cutTest (j + 1) f - cutTest j f)) q μ ≤
        ENNReal.ofReal (2 * C_p * ((j : ℝ) + 1) ^ (-7 : ℝ)) := by
    intro j
    let δ : RealTest := cutTest (j + 1) f - cutTest j f
    have hδ_comp : HasCompactSupport (δ : E3 → ℝ) :=
      (cutTest_hasCompactSupport (j + 1) f).sub (cutTest_hasCompactSupport j f)
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hδ_supp : tsupport (δ : E3 → ℝ) ⊆ Metric.closedBall (0 : E3) (2 * ((j : ℝ) + 2)) := by
      refine (tsupport_sub _ _).trans (Set.union_subset ?_ ?_)
      · have h := cutTest_tsupport_subset (j + 1) f
        rwa [show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring] at h
      · exact (cutTest_tsupport_subset j f).trans (Metric.closedBall_subset_closedBall (by linarith))
    let M_j : ℝ := 2 * S₁₀ * ((j : ℝ) + 1) ^ (-10 : ℝ)
    have hMj_nn : 0 ≤ M_j := by dsimp [M_j]; positivity
    have hδ_bdd : ∀ x : E3, |δ x| ≤ M_j := by
      intro x
      by_cases hx : ‖x‖ ≤ (j : ℝ) + 1
      · have h1 : cutTest (j + 1) f x = f x :=
          cutTest_eq_self_of_norm_le (hx.trans (by push_cast; linarith))
        have h2 : cutTest j f x = f x := cutTest_eq_self_of_norm_le hx
        change |cutTest (j + 1) f x - cutTest j f x| ≤ M_j
        rw [h1, h2, sub_self, abs_zero]; exact hMj_nn
      · push Not at hx
        have hfx_le : |f x| ≤ S₁₀ * ((j : ℝ) + 1) ^ (-10 : ℝ) := by
          have hsem := SchwartzMap.le_seminorm ℝ 10 0 f x
          simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hsem
          have hpow : ((j : ℝ) + 1) ^ 10 ≤ ‖x‖ ^ 10 := pow_le_pow_left₀ hj1_pos.le hx.le 10
          have h1 : ((j : ℝ) + 1) ^ 10 * |f x| ≤ S₁₀ :=
            (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)).trans hsem
          rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg hj1_pos.le,
            Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hj1_pos 10)]
          linarith
        have h1 : |cutTest (j + 1) f x| ≤ |f x| := by
          rw [cutTest_apply, abs_mul, abs_of_nonneg (stdBump12.nonneg' _)]
          exact mul_le_of_le_one_left (abs_nonneg _) stdBump12.le_one
        have h2 : |cutTest j f x| ≤ |f x| := by
          rw [cutTest_apply, abs_mul, abs_of_nonneg (stdBump12.nonneg' _)]
          exact mul_le_of_le_one_left (abs_nonneg _) stdBump12.le_one
        change |cutTest (j + 1) f x - cutTest j f x| ≤ M_j
        have htri := abs_sub_le (cutTest (j + 1) f x) 0 (cutTest j f x)
        rw [sub_zero, zero_sub, abs_neg] at htri
        dsimp [M_j]; linarith
    let b_j : ContDiffBump (0 : E3) := ⟨2 * ((j : ℝ) + 2), 2 * ((j : ℝ) + 2) + 1, by positivity, by linarith⟩
    let ψ_j : RealTest := b_j.hasCompactSupport.toSchwartzMap (b_j.contDiff (n := (⊤ : ℕ∞)))
    let g₁ : RealTest := δ + M_j • ψ_j
    let g₂ : RealTest := M_j • ψ_j
    have hg_bound : ∀ g : RealTest, HasCompactSupport (g : E3 → ℝ) →
        (∀ x : E3, 0 ≤ g x) → (∀ x : E3, g x ≤ 2 * M_j) →
        tsupport (g : E3 → ℝ) ⊆ Metric.closedBall (0 : E3) (2 * ((j : ℝ) + 2) + 1) →
        eLpNorm (fun ξ : TemperedField => ξ g) q μ ≤
          ENNReal.ofReal (C_p * ((j : ℝ) + 1) ^ (-7 : ℝ)) := by
      intro g hg_comp hg_nn hg_le hg_ball
      set R_j : ℝ := 2 * ((j : ℝ) + 2) + 1
      have hRj_le : R_j ≤ 5 * ((j : ℝ) + 1) := by dsimp [R_j]; linarith
      have hvol_ball : (volume (Metric.closedBall (0 : E3) R_j)).toReal ≤ C_vol * ((j : ℝ) + 1) ^ 3 := by
        rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
        have hcube : R_j ^ 3 ≤ (5 * ((j : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ (by positivity) hRj_le 3
        dsimp [C_vol]
        have : (5 * ((j : ℝ) + 1)) ^ 3 = 125 * ((j : ℝ) + 1) ^ 3 := by ring
        nlinarith [Real.pi_pos]
      have hL1 : ∫ x : E3, |g x| ≤ 4 * S₁₀ * C_vol * ((j : ℝ) + 1) ^ (-7 : ℝ) := by
        have h1 : ∫ x : E3, |g x| = ∫ x in Metric.closedBall (0 : E3) R_j, g x := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            simp [image_eq_zero_of_notMem_tsupport (fun hm => hx (hg_ball hm))]]
          exact setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun x _ => abs_of_nonneg (hg_nn x)
        rw [h1]
        have hle_const : ∫ x in Metric.closedBall (0 : E3) R_j, g x ≤
            2 * M_j * (volume (Metric.closedBall (0 : E3) R_j)).toReal := by
          have hconst : ∫ _x in Metric.closedBall (0 : E3) R_j, (2 * M_j) =
              2 * M_j * (volume (Metric.closedBall (0 : E3) R_j)).toReal := by
            rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
          rw [← hconst]
          exact setIntegral_mono_on (g.integrable (μ := volume)).integrableOn
            (integrableOn_const (measure_closedBall_lt_top (x := (0 : E3)) (r := R_j)).ne)
            Metric.isClosed_closedBall.measurableSet fun x _ => hg_le x
        calc ∫ x in Metric.closedBall (0 : E3) R_j, g x
            ≤ 2 * M_j * (volume (Metric.closedBall (0 : E3) R_j)).toReal := hle_const
          _ ≤ 2 * M_j * (C_vol * ((j : ℝ) + 1) ^ 3) :=
              mul_le_mul_of_nonneg_left hvol_ball (by positivity)
          _ = 4 * S₁₀ * C_vol * (((j : ℝ) + 1) ^ (-10 : ℝ) * ((j : ℝ) + 1) ^ (3 : ℝ)) := by
              dsimp [M_j]; rw [Real.rpow_ofNat]; ring
          _ = 4 * S₁₀ * C_vol * ((j : ℝ) + 1) ^ (-7 : ℝ) := by
              rw [← Real.rpow_add hj1_pos]; norm_num
      have hL2 : ∫ x : E3, (g x) ^ 2 ≤ (4 * S₁₀) ^ 2 * C_vol * ((j : ℝ) + 1) ^ (-14 : ℝ) := by
        have h1 : ∫ x : E3, (g x) ^ 2 = ∫ x in Metric.closedBall (0 : E3) R_j, (g x) ^ 2 :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            simp [image_eq_zero_of_notMem_tsupport (fun hm => hx (hg_ball hm))]).symm
        rw [h1]
        have hg2_int : Integrable (fun x : E3 => (g x) ^ 2) volume := by
          refine ((g.integrable (μ := volume)).abs.const_mul (2 * M_j)).mono'
            (g.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), sq, abs_of_nonneg (hg_nn x)]
          exact mul_le_mul_of_nonneg_right (hg_le x) (hg_nn x)
        have hle_const : ∫ x in Metric.closedBall (0 : E3) R_j, (g x) ^ 2 ≤
            (2 * M_j) ^ 2 * (volume (Metric.closedBall (0 : E3) R_j)).toReal := by
          have hconst : ∫ _x in Metric.closedBall (0 : E3) R_j, (2 * M_j) ^ 2 =
              (2 * M_j) ^ 2 * (volume (Metric.closedBall (0 : E3) R_j)).toReal := by
            rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
          rw [← hconst]
          exact setIntegral_mono_on hg2_int.integrableOn
            (integrableOn_const (measure_closedBall_lt_top (x := (0 : E3)) (r := R_j)).ne)
            Metric.isClosed_closedBall.measurableSet fun x _ =>
              pow_le_pow_left₀ (hg_nn x) (hg_le x) 2
        have hpow17 : ((j : ℝ) + 1) ^ (-17 : ℝ) ≤ ((j : ℝ) + 1) ^ (-14 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by norm_num)
        have hpow20 : (((j : ℝ) + 1) ^ (-10 : ℝ)) ^ 2 * ((j : ℝ) + 1) ^ (3 : ℝ) = ((j : ℝ) + 1) ^ (-17 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hj1_pos.le, ← Real.rpow_add hj1_pos]
          norm_num
        calc ∫ x in Metric.closedBall (0 : E3) R_j, (g x) ^ 2
            ≤ (2 * M_j) ^ 2 * (volume (Metric.closedBall (0 : E3) R_j)).toReal := hle_const
          _ ≤ (2 * M_j) ^ 2 * (C_vol * ((j : ℝ) + 1) ^ 3) :=
              mul_le_mul_of_nonneg_left hvol_ball (sq_nonneg _)
          _ = (4 * S₁₀) ^ 2 * C_vol * ((((j : ℝ) + 1) ^ (-10 : ℝ)) ^ 2 * ((j : ℝ) + 1) ^ (3 : ℝ)) := by
              dsimp [M_j]; rw [Real.rpow_ofNat]; ring
          _ = (4 * S₁₀) ^ 2 * C_vol * ((j : ℝ) + 1) ^ (-17 : ℝ) := by rw [hpow20]
          _ ≤ (4 * S₁₀) ^ 2 * C_vol * ((j : ℝ) + 1) ^ (-14 : ℝ) :=
              mul_le_mul_of_nonneg_left hpow17 (by positivity)
      have hvar_g : fieldVar S.criticalLaw g ≤ C_var * ((j : ℝ) + 1) ^ (-14 : ℝ) := by
        unfold fieldVar
        rw [hrep_comp g g hg_comp hg_comp]
        have hraw := (hbil g g).2.2
        have heq_abs : ∫ x : E3, ∫ y : E3, g x * g y * G (x - y) =
            ∫ x : E3, ∫ y : E3, |g x| * |g y| * G (x - y) := by
          congr 1; ext x; congr 1; ext y; rw [abs_of_nonneg (hg_nn x), abs_of_nonneg (hg_nn y)]
        rw [heq_abs]
        have hL1_sq : (∫ x : E3, |g x|) * (∫ y : E3, |g y|) ≤
            (4 * S₁₀ * C_vol) ^ 2 * ((j : ℝ) + 1) ^ (-14 : ℝ) := by
          have hnn : 0 ≤ ∫ x : E3, |g x| := integral_nonneg fun _ => abs_nonneg _
          calc (∫ x : E3, |g x|) * (∫ y : E3, |g y|)
              ≤ (4 * S₁₀ * C_vol * ((j : ℝ) + 1) ^ (-7 : ℝ)) *
                  (4 * S₁₀ * C_vol * ((j : ℝ) + 1) ^ (-7 : ℝ)) :=
                mul_le_mul hL1 hL1 hnn (by positivity)
            _ = (4 * S₁₀ * C_vol) ^ 2 * (((j : ℝ) + 1) ^ (-7 : ℝ) * ((j : ℝ) + 1) ^ (-7 : ℝ)) := by ring
            _ = (4 * S₁₀ * C_vol) ^ 2 * ((j : ℝ) + 1) ^ (-14 : ℝ) := by
                rw [← Real.rpow_add hj1_pos]; norm_num
        calc ∫ x : E3, ∫ y : E3, |g x| * |g y| * G (x - y)
            ≤ K_far * (∫ x : E3, |g x|) * (∫ y : E3, |g y|) +
                (I_near / 2) * ((∫ x : E3, (g x) ^ 2) + (∫ y : E3, (g y) ^ 2)) := hraw
          _ = K_far * ((∫ x : E3, |g x|) * (∫ y : E3, |g y|)) + I_near * (∫ x : E3, (g x) ^ 2) := by ring
          _ ≤ K_far * ((4 * S₁₀ * C_vol) ^ 2 * ((j : ℝ) + 1) ^ (-14 : ℝ)) +
                I_near * ((4 * S₁₀) ^ 2 * C_vol * ((j : ℝ) + 1) ^ (-14 : ℝ)) :=
              add_le_add (mul_le_mul_of_nonneg_left hL1_sq hKfar)
                (mul_le_mul_of_nonneg_left hL2 hInear)
          _ = C_var * ((j : ℝ) + 1) ^ (-14 : ℝ) := by dsimp [C_var]; ring
      have hwick_g := hwick_comp p g hg_comp hg_nn
      have hvar_nn : 0 ≤ fieldVar S.criticalLaw g := by
        unfold fieldVar fieldCov; exact integral_nonneg fun _ => mul_self_nonneg _
      have hmom : ∫ ξ : TemperedField, (ξ g) ^ (2 * p) ∂μ ≤
          (C_p * ((j : ℝ) + 1) ^ (-7 : ℝ)) ^ (2 * p) := by
        have hrhs_eq : (C_p * ((j : ℝ) + 1) ^ (-7 : ℝ)) ^ (2 * p) =
            (Nat.doubleFactorial (2 * p - 1) : ℝ) * (C_var * ((j : ℝ) + 1) ^ (-14 : ℝ)) ^ p := by
          rw [mul_pow, mul_pow]
          have h1 : C_p ^ (2 * p) = (Nat.doubleFactorial (2 * p - 1) : ℝ) * C_var ^ p := by
            dsimp [C_p]
            rw [← Real.rpow_natCast _ (2 * p), ← Real.rpow_mul (by positivity),
              inv_mul_cancel₀ h2p_pos.ne', Real.rpow_one]
          have h2 : (((j : ℝ) + 1) ^ (-7 : ℝ)) ^ (2 * p) = (((j : ℝ) + 1) ^ (-14 : ℝ)) ^ p := by
            rw [← Real.rpow_natCast _ (2 * p), ← Real.rpow_mul hj1_pos.le,
              ← Real.rpow_natCast _ p, ← Real.rpow_mul hj1_pos.le]
            congr 1; push_cast; ring
          rw [h1, h2]; ring
        rw [hrhs_eq]
        exact hwick_g.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hvar_nn hvar_g p)
          (Nat.cast_nonneg _))
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2p_ne0 h2p_neTop
        (continuous_eval_const g).aestronglyMeasurable, h2p_toReal]
      have hlint_eq : (∫⁻ ξ : TemperedField, ‖ξ g‖ₑ ^ ((2 * p : ℕ) : ℝ) ∂μ) =
          ENNReal.ofReal (∫ ξ : TemperedField, (ξ g) ^ (2 * p) ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hmem_comp p g hg_comp)
          (Eventually.of_forall fun ξ => show 0 ≤ (ξ g) ^ (2 * p) by rw [pow_mul]; positivity)]
        refine lintegral_congr fun ξ => ?_
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _),
          pow_mul, sq_abs, ← pow_mul]
      rw [hlint_eq]
      calc (ENNReal.ofReal (∫ ξ : TemperedField, (ξ g) ^ (2 * p) ∂μ)) ^ (1 / ((2 * p : ℕ) : ℝ))
          ≤ (ENNReal.ofReal ((C_p * ((j : ℝ) + 1) ^ (-7 : ℝ)) ^ (2 * p))) ^ (1 / ((2 * p : ℕ) : ℝ)) := by
            gcongr
        _ = ENNReal.ofReal (((C_p * ((j : ℝ) + 1) ^ (-7 : ℝ)) ^ (2 * p)) ^ (1 / ((2 * p : ℕ) : ℝ))) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
        _ = ENNReal.ofReal (C_p * ((j : ℝ) + 1) ^ (-7 : ℝ)) := by
            congr 1
            rw [← Real.rpow_natCast _ (2 * p), ← Real.rpow_mul (by positivity),
              one_div, mul_inv_cancel₀ h2p_pos.ne', Real.rpow_one]
    have hg₁_eLp : eLpNorm (fun ξ : TemperedField => ξ g₁) q μ ≤
        ENNReal.ofReal (C_p * ((j : ℝ) + 1) ^ (-7 : ℝ)) := by
      refine hg_bound g₁ (hδ_comp.add (b_j.hasCompactSupport.mul_left)) ?_ ?_ ?_
      · intro x
        change 0 ≤ δ x + M_j * (b_j : E3 → ℝ) x
        by_cases hx : x ∈ Metric.closedBall (0 : E3) (2 * ((j : ℝ) + 2))
        · rw [b_j.one_of_mem_closedBall hx, mul_one]
          linarith [(abs_le.mp (hδ_bdd x)).1]
        · have h0 : δ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hδ_supp hm))
          rw [h0, zero_add]; exact mul_nonneg hMj_nn (b_j.nonneg' x)
      · intro x
        change δ x + M_j * (b_j : E3 → ℝ) x ≤ 2 * M_j
        have h1 := (abs_le.mp (hδ_bdd x)).2
        have h2 : M_j * (b_j : E3 → ℝ) x ≤ M_j * 1 := mul_le_mul_of_nonneg_left b_j.le_one hMj_nn
        linarith
      · refine (tsupport_add _ _).trans (Set.union_subset ?_ ?_)
        · exact hδ_supp.trans (Metric.closedBall_subset_closedBall (by linarith))
        · refine (tsupport_mul_subset_right (f := fun _ => M_j) (g := (b_j : E3 → ℝ))).trans ?_
          rw [b_j.tsupport_eq]
    have hg₂_eLp : eLpNorm (fun ξ : TemperedField => ξ g₂) q μ ≤
        ENNReal.ofReal (C_p * ((j : ℝ) + 1) ^ (-7 : ℝ)) := by
      refine hg_bound g₂ (b_j.hasCompactSupport.mul_left)
        (fun x => mul_nonneg hMj_nn (b_j.nonneg' x))
        (fun x => by
          change M_j * (b_j : E3 → ℝ) x ≤ 2 * M_j
          have : M_j * (b_j : E3 → ℝ) x ≤ M_j * 1 := mul_le_mul_of_nonneg_left b_j.le_one hMj_nn
          linarith)
        ((tsupport_mul_subset_right (f := fun _ => M_j) (g := (b_j : E3 → ℝ))).trans (by
          rw [b_j.tsupport_eq]))
    have hsplit_δ : (fun ξ : TemperedField => ξ δ) =
        (fun ξ : TemperedField => ξ g₁) - (fun ξ : TemperedField => ξ g₂) := by
      funext ξ; change ξ δ = ξ g₁ - ξ g₂
      have : δ = g₁ - g₂ := by dsimp [g₁, g₂]; abel
      rw [this, map_sub]
    rw [hsplit_δ]
    calc eLpNorm ((fun ξ : TemperedField => ξ g₁) - (fun ξ : TemperedField => ξ g₂)) q μ
        ≤ eLpNorm (fun ξ : TemperedField => ξ g₁) q μ +
            eLpNorm (fun ξ : TemperedField => ξ g₂) q μ :=
          eLpNorm_sub_le h1le
      _ ≤ ENNReal.ofReal (C_p * ((j : ℝ) + 1) ^ (-7 : ℝ)) +
            ENNReal.ofReal (C_p * ((j : ℝ) + 1) ^ (-7 : ℝ)) := add_le_add hg₁_eLp hg₂_eLp
      _ = ENNReal.ofReal (2 * C_p * ((j : ℝ) + 1) ^ (-7 : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  -- Telescoping bound
  have hcauchy_eLp : ∀ m k : ℕ, m ≤ k →
      eLpNorm (fun ξ : TemperedField => ξ (cutTest k f) - ξ (cutTest m f)) q μ ≤
        ENNReal.ofReal (4 * C_p / ((m : ℝ) + 1)) := by
    intro m k hmk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    have htele : ∀ d : ℕ,
        eLpNorm (fun ξ : TemperedField => ξ (cutTest (m + d) f) - ξ (cutTest m f)) q μ ≤
          ENNReal.ofReal (4 * C_p * (1 / ((m : ℝ) + 1) - 1 / (((m + d : ℕ) : ℝ) + 1))) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hsplit : (fun ξ : TemperedField => ξ (cutTest (m + (d + 1)) f) - ξ (cutTest m f)) =
            (fun ξ : TemperedField => ξ (cutTest (m + d + 1) f - cutTest (m + d) f)) +
            (fun ξ : TemperedField => ξ (cutTest (m + d) f) - ξ (cutTest m f)) := by
          funext ξ; simp only [Pi.add_apply, map_sub]; ring_nf
        rw [hsplit]
        have hstep := hshell_eLp (m + d)
        have h7_le : 2 * C_p * (((m + d : ℕ) : ℝ) + 1) ^ (-7 : ℝ) ≤
            4 * C_p * (1 / (((m + d : ℕ) : ℝ) + 1) - 1 / (((m + d + 1 : ℕ) : ℝ) + 1)) := by
          set t : ℝ := ((m + d : ℕ) : ℝ) + 1
          have ht1 : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) (m + d)]
          have ht_pos : 0 < t := by linarith
          have hdiff_eq : 1 / t - 1 / (((m + d + 1 : ℕ) : ℝ) + 1) = 1 / (t * (t + 1)) := by
            have : (((m + d + 1 : ℕ) : ℝ) + 1) = t + 1 := by dsimp [t]; push_cast; ring
            rw [this]; field_simp; ring
          rw [hdiff_eq]
          have hpow_le : t ^ (-7 : ℝ) ≤ 2 * (1 / (t * (t + 1))) := by
            have h1 : t ^ (-7 : ℝ) ≤ t ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
            have h2 : t ^ (-2 : ℝ) = 1 / t ^ 2 := by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
                Real.rpow_natCast, one_div]
            have h3 : 1 / t ^ 2 ≤ 2 * (1 / (t * (t + 1))) := by
              rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos ht_pos) (by positivity)]
              nlinarith
            linarith
          have := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 2 * C_p)
          linarith
        have hsub_nn : 0 ≤ 1 / ((m : ℝ) + 1) - 1 / (((m + d : ℕ) : ℝ) + 1) := by
          refine sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) ?_)
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
        have hsub_nn2 : 0 ≤ 1 / (((m + d : ℕ) : ℝ) + 1) - 1 / (((m + d + 1 : ℕ) : ℝ) + 1) := by
          refine sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) ?_)
          push_cast; linarith
        calc eLpNorm _ q μ
            ≤ eLpNorm (fun ξ : TemperedField => ξ (cutTest (m + d + 1) f - cutTest (m + d) f)) q μ +
                eLpNorm (fun ξ : TemperedField => ξ (cutTest (m + d) f) - ξ (cutTest m f)) q μ :=
              eLpNorm_add_le h1le
          _ ≤ ENNReal.ofReal (4 * C_p * (1 / (((m + d : ℕ) : ℝ) + 1) - 1 / (((m + d + 1 : ℕ) : ℝ) + 1))) +
                ENNReal.ofReal (4 * C_p * (1 / ((m : ℝ) + 1) - 1 / (((m + d : ℕ) : ℝ) + 1))) :=
              add_le_add (hstep.trans (ENNReal.ofReal_le_ofReal h7_le)) ih
          _ = ENNReal.ofReal (4 * C_p * (1 / ((m : ℝ) + 1) - 1 / (((m + (d + 1) : ℕ) : ℝ) + 1))) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              have hcast : (((m + (d + 1) : ℕ) : ℝ) + 1) = (((m + d + 1 : ℕ) : ℝ) + 1) := by
                push_cast; ring
              rw [hcast]; ring
    refine (htele d).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpos : (0 : ℝ) ≤ 1 / (((m + d : ℕ) : ℝ) + 1) := by positivity
    have h1 : 1 / ((m : ℝ) + 1) - 1 / (((m + d : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by linarith
    calc 4 * C_p * (1 / ((m : ℝ) + 1) - 1 / (((m + d : ℕ) : ℝ) + 1))
        ≤ 4 * C_p * (1 / ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * C_p / ((m : ℝ) + 1) := by ring
  -- Fatou as k → ∞
  have hfatou : ∀ m : ℕ,
      ∫⁻ ξ : TemperedField, ‖ξ f - ξ (cutTest m f)‖ₑ ^ ((2 * p : ℕ) : ℝ) ∂μ ≤
        ENNReal.ofReal ((4 * C_p / ((m : ℝ) + 1)) ^ (2 * p)) := by
    intro m
    have hpt_lim : ∀ ξ : TemperedField,
        Tendsto (fun k : ℕ => ‖ξ (cutTest (m + k) f) - ξ (cutTest m f)‖ₑ ^ ((2 * p : ℕ) : ℝ))
          atTop (𝓝 (‖ξ f - ξ (cutTest m f)‖ₑ ^ ((2 * p : ℕ) : ℝ))) := fun ξ => by
      have h1 : Tendsto (fun k : ℕ => ξ (cutTest (m + k) f) - ξ (cutTest m f)) atTop
          (𝓝 (ξ f - ξ (cutTest m f))) := by
        have hcut : Tendsto (fun k : ℕ => cutTest (m + k) f) atTop (𝓝 f) := by
          have hcomp : (fun k : ℕ => cutTest (m + k) f) = (fun n => cutTest n f) ∘ (fun k => k + m) := by
            funext k; simp [add_comm]
          rw [hcomp]
          exact (cutTest_tendsto f).comp (tendsto_add_atTop_nat m)
        exact ((ξ.continuous.tendsto f).comp hcut).sub tendsto_const_nhds
      have h2 : Continuous (fun t : ℝ => ‖t‖ₑ ^ ((2 * p : ℕ) : ℝ)) :=
        (ENNReal.continuous_rpow_const).comp continuous_eNorm
      exact (h2.tendsto _).comp h1
    have hle_liminf : ∀ ξ : TemperedField,
        ‖ξ f - ξ (cutTest m f)‖ₑ ^ ((2 * p : ℕ) : ℝ) =
          liminf (fun k : ℕ => ‖ξ (cutTest (m + k) f) - ξ (cutTest m f)‖ₑ ^ ((2 * p : ℕ) : ℝ)) atTop :=
      fun ξ => (hpt_lim ξ).liminf_eq.symm
    calc ∫⁻ ξ : TemperedField, ‖ξ f - ξ (cutTest m f)‖ₑ ^ ((2 * p : ℕ) : ℝ) ∂μ
        = ∫⁻ ξ : TemperedField, liminf (fun k : ℕ =>
            ‖ξ (cutTest (m + k) f) - ξ (cutTest m f)‖ₑ ^ ((2 * p : ℕ) : ℝ)) atTop ∂μ :=
          lintegral_congr hle_liminf
      _ ≤ liminf (fun k : ℕ => ∫⁻ ξ : TemperedField,
            ‖ξ (cutTest (m + k) f) - ξ (cutTest m f)‖ₑ ^ ((2 * p : ℕ) : ℝ) ∂μ) atTop :=
          lintegral_liminf_le fun k =>
            (((continuous_eval_const _).sub (continuous_eval_const _)).measurable.eNorm).pow_const _
      _ ≤ ENNReal.ofReal ((4 * C_p / ((m : ℝ) + 1)) ^ (2 * p)) := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun k => ?_).frequently
          have hc := hcauchy_eLp m (m + k) (Nat.le_add_right m k)
          have hsub_meas : AEStronglyMeasurable
              (fun ξ : TemperedField => ξ (cutTest (m + k) f) - ξ (cutTest m f)) μ :=
            (show Continuous (fun ξ : TemperedField => ξ (cutTest (m + k) f) - ξ (cutTest m f)) from
              (continuous_eval_const _).sub (continuous_eval_const _)).aestronglyMeasurable
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2p_ne0 h2p_neTop hsub_meas, h2p_toReal] at hc
          have hpow := ENNReal.rpow_le_rpow hc h2p_pos.le
          rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ h2p_pos.ne', ENNReal.rpow_one,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) h2p_pos.le, Real.rpow_natCast] at hpow
          exact hpow
  have heNorm_eq : ∀ (x : ℝ), ‖x ^ (2 * p)‖ₑ = ‖x‖ₑ ^ ((2 * p : ℕ) : ℝ) := fun x => by
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_pow,
      ENNReal.ofReal_pow (abs_nonneg x), ENNReal.rpow_natCast]
  have heNorm_eq2 : ∀ (x : ℝ), ‖x‖ₑ ^ ((2 * p : ℕ) : ℝ) = ENNReal.ofReal (x ^ (2 * p)) := fun x => by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg x),
      pow_mul, sq_abs, ← pow_mul]
  have hdiff_int : ∀ m : ℕ, Integrable (fun ξ : TemperedField => (ξ f - ξ (cutTest m f)) ^ (2 * p)) μ := fun m => by
    refine ⟨(((continuous_eval_const f).sub (continuous_eval_const (cutTest m f))).pow (2 * p)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [heNorm_eq]
    exact lt_of_le_of_lt (hfatou m) ENNReal.ofReal_lt_top
  have hdiff_le : ∀ m : ℕ, ∫ ξ : TemperedField, (ξ f - ξ (cutTest m f)) ^ (2 * p) ∂μ ≤
      (4 * C_p / ((m : ℝ) + 1)) ^ (2 * p) := fun m => by
    have h1 := hfatou m
    have heq : (∫⁻ ξ : TemperedField, ‖ξ f - ξ (cutTest m f)‖ₑ ^ ((2 * p : ℕ) : ℝ) ∂μ) =
        ENNReal.ofReal (∫ ξ : TemperedField, (ξ f - ξ (cutTest m f)) ^ (2 * p) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hdiff_int m)
        (Eventually.of_forall fun ξ => show 0 ≤ (ξ f - ξ (cutTest m f)) ^ (2 * p) by rw [pow_mul]; positivity)]
      exact lintegral_congr fun ξ => heNorm_eq2 _
    rw [heq] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hmem_f : MemLp (fun ξ : TemperedField => ξ f) q μ := by
    have h0_mem : MemLp (fun ξ : TemperedField => ξ (cutTest 0 f)) q μ := by
      rw [memLp_iff_eLpNorm_of_ne_zero h2p_ne0]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2p_ne0 h2p_neTop
        (continuous_eval_const _).aestronglyMeasurable, h2p_toReal]
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      have hlt := (hmem_comp p (cutTest 0 f) (cutTest_hasCompactSupport 0 f)).2
      unfold HasFiniteIntegral at hlt
      simp_rw [← heNorm_eq]
      exact hlt.ne
    have hd0_mem : MemLp (fun ξ : TemperedField => ξ f - ξ (cutTest 0 f)) q μ := by
      rw [memLp_iff_eLpNorm_of_ne_zero h2p_ne0]
      have hsub_meas : AEStronglyMeasurable (fun ξ : TemperedField => ξ f - ξ (cutTest 0 f)) μ :=
        (show Continuous (fun ξ : TemperedField => ξ f - ξ (cutTest 0 f)) from
          (continuous_eval_const f).sub (continuous_eval_const _)).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2p_ne0 h2p_neTop hsub_meas, h2p_toReal]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (lt_of_le_of_lt (hfatou 0) ENNReal.ofReal_lt_top).ne
    have heq : (fun ξ : TemperedField => ξ f) =
        (fun ξ : TemperedField => ξ f - ξ (cutTest 0 f)) + (fun ξ : TemperedField => ξ (cutTest 0 f)) := by
      funext ξ; simp
    rw [heq]; exact hd0_mem.add h0_mem
  refine ⟨hmem_f, ?_⟩
  refine squeeze_zero (fun m => integral_nonneg fun ξ => by rw [pow_mul]; positivity) hdiff_le ?_
  have hinv : Tendsto (fun m : ℕ => 4 * C_p / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [div_eq_mul_inv, mul_zero] using h1.const_mul (4 * C_p)
  simpa [zero_pow (by omega : 2 * p ≠ 0)] using hinv.pow (2 * p)

/-- Stage D: Extend `hmean_zero`, `hmemLp`, `hrep`, `hwick_cont`, and `hpaired_upper_cont`
from compactly supported tests to ALL `RealTest` via `cutTest_L2p_converge`. -/
private lemma extend_to_all_realTest
    {S : Phi4Setup} (hK : Goel261KInputs S) (hH : HuangInputs S)
    {G : E3 → ℝ} {k_seq n_seq : ℕ → ℕ}
    (hn_pos : ∀ j, 1 ≤ n_seq j)
    (hG_loc : LocallyIntegrable G volume)
    (hG_nn : ∀ᵐ x : E3 ∂volume, 0 ≤ G x)
    (hA_short : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 → c * r⁻¹ ≤ cubeAverage G r ∧ cubeAverage G r ≤ C * r⁻¹)
    (hrough : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ s R : ℝ, 0 < s → s ≤ R →
        c * (R / s) ≤ cubeAverage G s / cubeAverage G R ∧
        cubeAverage G s / cubeAverage G R ≤ C * (R / s) ^ ((3 : ℝ) / 2))
    (hG_comp : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᵐ x : E3 ∂volume, c * cubeAverage G ‖x‖ ≤ G x ∧ G x ≤ C * cubeAverage G ‖x‖)
    (hdiag : ∀ (P : FieldPoly), (∀ k j, HasCompactSupport (P.tests k j : E3 → ℝ)) →
      Tendsto
        (fun m => ∫ φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) P φ
          ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))))
        atTop (𝓝 (∫ ξ, P.eval ξ ∂S.criticalLaw.toMeasure)))
    (hrep_comp : ∀ f h : RealTest, HasCompactSupport (f : E3 → ℝ) → HasCompactSupport (h : E3 → ℝ) →
      fieldCov S.criticalLaw f h = ∫ x : E3, ∫ y : E3, f x * h y * G (x - y))
    (hmem_comp : ∀ (p : ℕ) (f : RealTest), HasCompactSupport (f : E3 → ℝ) →
      Integrable (fun ξ : TemperedField => (ξ f) ^ (2 * p)) S.criticalLaw.toMeasure) :
    RepresentsCovDensity S.criticalLaw G ∧
    (∀ f : RealTest, fieldMean S.criticalLaw f = 0) ∧
    (∀ (p : ℕ) (f : RealTest), MemLp (fun ξ : TemperedField => ξ f) p S.criticalLaw.toMeasure) ∧
    (∀ (p : ℕ) (f : RealTest), (∀ x : E3, 0 ≤ f x) →
      ∫ ξ : TemperedField, (ξ f) ^ (2 * p) ∂S.criticalLaw.toMeasure ≤
        (Nat.doubleFactorial (2 * p - 1) : ℝ) * (fieldVar S.criticalLaw f) ^ p) ∧
    (∀ f₁ f₂ f₃ f₄ : RealTest,
      (∀ x, 0 ≤ f₁ x) → (∀ x, 0 ≤ f₂ x) → (∀ x, 0 ≤ f₃ x) → (∀ x, 0 ≤ f₄ x) →
      let D := (-1 / 2 : ℝ) * fieldFourthCumulant S.criticalLaw f₁ f₂ f₃ f₄
      0 ≤ D ∧
      D ≤ fieldCov S.criticalLaw f₁ f₂ * fieldCov S.criticalLaw f₃ f₄ ∧
      D ≤ fieldCov S.criticalLaw f₁ f₃ * fieldCov S.criticalLaw f₂ f₄ ∧
      D ≤ fieldCov S.criticalLaw f₁ f₄ * fieldCov S.criticalLaw f₂ f₃) := by
  set μ := S.criticalLaw.toMeasure
  obtain ⟨K_far, I_near, hKfar, hInear, hbil⟩ :=
    G_bilinear_L1L2_bound hG_loc hG_nn hA_short hrough hG_comp
  -- Step 1: Compact-support mean zero, Wick, and paired upper bounds directly from hdiag
  have hmean_comp : ∀ f : RealTest, HasCompactSupport (f : E3 → ℝ) → fieldMean S.criticalLaw f = 0 := by
    intro f hf
    let P1 : FieldPoly := monomialPoly 1 (fun _ => f)
    have ht := hdiag P1 (fun _ _ => hf)
    have hzero : ∀ m, ∫ φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) P1 φ
        ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))) = 0 := fun m => by
      have h1 : ∀ φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) P1 φ =
          latticeSmear (n_seq m) (dyadicHalf (k_seq m)) f φ := fun φ => by
        rw [monomialPoly_evalLat]; simp
      simp_rw [h1]
      exact LatticeBasics.latticeGibbsMeasure_mean_zero _ _ S.lam _ S.hlam _
    simp_rw [hzero] at ht
    have hlim0 := tendsto_nhds_unique ht tendsto_const_nhds
    have hP1 : ∀ ξ : TemperedField, P1.eval ξ = ξ f := fun ξ => by rw [monomialPoly_eval, Fin.prod_univ_one]
    unfold fieldMean; simpa only [hP1] using hlim0
  have hwick_comp : ∀ (p : ℕ) (f : RealTest), HasCompactSupport (f : E3 → ℝ) → (∀ x : E3, 0 ≤ f x) →
      ∫ ξ : TemperedField, (ξ f) ^ (2 * p) ∂μ ≤
        (Nat.doubleFactorial (2 * p - 1) : ℝ) * (fieldVar S.criticalLaw f) ^ p := by
    intro p f hf hfnn
    let P2p : FieldPoly := monomialPoly (2 * p) (fun _ => f)
    let P2 : FieldPoly := monomialPoly 2 (fun _ => f)
    have h2p := hdiag P2p (fun _ _ => hf)
    have h2 := hdiag P2 (fun _ _ => hf)
    have hP2p_lat : ∀ m φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) P2p φ =
        (latticeSmear (n_seq m) (dyadicHalf (k_seq m)) f φ) ^ (2 * p) := fun m φ => by
      rw [monomialPoly_evalLat]; simp
    have hP2p_cont : ∀ ξ, P2p.eval ξ = (ξ f) ^ (2 * p) := fun ξ => by rw [monomialPoly_eval]; simp
    have hP2_lat : ∀ m φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) P2 φ =
        (latticeSmear (n_seq m) (dyadicHalf (k_seq m)) f φ) ^ 2 := fun m φ => by
      rw [monomialPoly_evalLat]; simp
    have hP2_cont : ∀ ξ, P2.eval ξ = (ξ f) ^ 2 := fun ξ => by rw [monomialPoly_eval]; simp
    simp_rw [hP2p_lat, hP2p_cont] at h2p
    simp_rw [hP2_lat, hP2_cont] at h2
    have hvar_eq : fieldVar S.criticalLaw f = ∫ ξ : TemperedField, (ξ f) ^ 2 ∂μ := by
      unfold fieldVar fieldCov; rw [hmean_comp f hf]; simp [sq, μ]
    rw [hvar_eq]
    refine le_of_tendsto_of_tendsto h2p ((h2.pow p).const_mul (Nat.doubleFactorial (2 * p - 1) : ℝ))
      (Eventually.of_forall fun m => ?_)
    exact hH.wick_even (n_seq m) (dyadicHalf (k_seq m)) (hn_pos m) (S.b_c (n_seq m)) p
      (fun u => f (sitePos _ _ u)) (fun u => hfnn _)
  have hpaired_comp : ∀ f₁ f₂ f₃ f₄ : RealTest,
      HasCompactSupport (f₁ : E3 → ℝ) → HasCompactSupport (f₂ : E3 → ℝ) →
      HasCompactSupport (f₃ : E3 → ℝ) → HasCompactSupport (f₄ : E3 → ℝ) →
      (∀ x, 0 ≤ f₁ x) → (∀ x, 0 ≤ f₂ x) → (∀ x, 0 ≤ f₃ x) → (∀ x, 0 ≤ f₄ x) →
      let D := (-1 / 2 : ℝ) * fieldFourthCumulant S.criticalLaw f₁ f₂ f₃ f₄
      0 ≤ D ∧
      D ≤ fieldCov S.criticalLaw f₁ f₂ * fieldCov S.criticalLaw f₃ f₄ ∧
      D ≤ fieldCov S.criticalLaw f₁ f₃ * fieldCov S.criticalLaw f₂ f₄ ∧
      D ≤ fieldCov S.criticalLaw f₁ f₄ * fieldCov S.criticalLaw f₂ f₃ := by
    intro f₁ f₂ f₃ f₄ hc₁ hc₂ hc₃ hc₄ hn₁ hn₂ hn₃ hn₄
    have hcov_t : ∀ a b : RealTest, HasCompactSupport (a : E3 → ℝ) → HasCompactSupport (b : E3 → ℝ) →
        Tendsto (fun m => ∫ φ, latticeSmear (n_seq m) (dyadicHalf (k_seq m)) a φ *
            latticeSmear (n_seq m) (dyadicHalf (k_seq m)) b φ
            ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))))
          atTop (𝓝 (fieldCov S.criticalLaw a b)) := by
      intro a b ha hb
      let P2 := monomialPoly 2 (fun i => if i = 0 then a else b)
      have h := hdiag P2 (fun _ j => by fin_cases j <;> assumption)
      have h1 : ∀ m φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) P2 φ =
          latticeSmear (n_seq m) (dyadicHalf (k_seq m)) a φ *
          latticeSmear (n_seq m) (dyadicHalf (k_seq m)) b φ := fun m φ => by
        rw [monomialPoly_evalLat, Fin.prod_univ_two]; simp
      have h2 : ∀ ξ, P2.eval ξ = ξ a * ξ b := fun ξ => by
        rw [monomialPoly_eval, Fin.prod_univ_two]; simp
      have hcov : fieldCov S.criticalLaw a b = ∫ ξ, ξ a * ξ b ∂μ := by
        unfold fieldCov; rw [hmean_comp a ha, hmean_comp b hb]; simp [μ]
      rw [hcov]; simpa only [h1, h2] using h
    have hm4_t : Tendsto (fun m => ∫ φ,
        latticeSmear (n_seq m) (dyadicHalf (k_seq m)) f₁ φ *
        latticeSmear (n_seq m) (dyadicHalf (k_seq m)) f₂ φ *
        latticeSmear (n_seq m) (dyadicHalf (k_seq m)) f₃ φ *
        latticeSmear (n_seq m) (dyadicHalf (k_seq m)) f₄ φ
        ∂(latticeGibbsMeasure (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))))
        atTop (𝓝 (∫ ξ, ξ f₁ * ξ f₂ * ξ f₃ * ξ f₄ ∂μ)) := by
      let P4 := monomialPoly 4 (fun i =>
        match i with | ⟨0, _⟩ => f₁ | ⟨1, _⟩ => f₂ | ⟨2, _⟩ => f₃ | ⟨3, _⟩ => f₄)
      have h := hdiag P4 (fun _ j => by fin_cases j <;> assumption)
      have h1 : ∀ m φ, evalLatPoly (n_seq m) (dyadicHalf (k_seq m)) P4 φ =
          latticeSmear (n_seq m) (dyadicHalf (k_seq m)) f₁ φ *
          latticeSmear (n_seq m) (dyadicHalf (k_seq m)) f₂ φ *
          latticeSmear (n_seq m) (dyadicHalf (k_seq m)) f₃ φ *
          latticeSmear (n_seq m) (dyadicHalf (k_seq m)) f₄ φ := fun m φ => by
        rw [monomialPoly_evalLat, Fin.prod_univ_four]
      have h2 : ∀ ξ, P4.eval ξ = ξ f₁ * ξ f₂ * ξ f₃ * ξ f₄ := fun ξ => by
        rw [monomialPoly_eval, Fin.prod_univ_four]
      simpa only [h1, h2] using h
    have h12 := hcov_t f₁ f₂ hc₁ hc₂
    have h34 := hcov_t f₃ f₄ hc₃ hc₄
    have h13 := hcov_t f₁ f₃ hc₁ hc₃
    have h24 := hcov_t f₂ f₄ hc₂ hc₄
    have h14 := hcov_t f₁ f₄ hc₁ hc₄
    have h23 := hcov_t f₂ f₃ hc₂ hc₃
    have hD_t : Tendsto (fun m =>
        latticeNegHalfCum4 (n_seq m) (dyadicHalf (k_seq m)) S.lam (S.b_c (n_seq m))
          (fun u => f₁ (sitePos _ _ u)) (fun u => f₂ (sitePos _ _ u))
          (fun u => f₃ (sitePos _ _ u)) (fun u => f₄ (sitePos _ _ u)))
        atTop (𝓝 ((-1 / 2 : ℝ) * fieldFourthCumulant S.criticalLaw f₁ f₂ f₃ f₄)) := by
      have hcum : fieldFourthCumulant S.criticalLaw f₁ f₂ f₃ f₄ =
          (∫ ξ, ξ f₁ * ξ f₂ * ξ f₃ * ξ f₄ ∂μ) -
          fieldCov S.criticalLaw f₁ f₂ * fieldCov S.criticalLaw f₃ f₄ -
          fieldCov S.criticalLaw f₁ f₃ * fieldCov S.criticalLaw f₂ f₄ -
          fieldCov S.criticalLaw f₁ f₄ * fieldCov S.criticalLaw f₂ f₃ := by
        unfold fieldFourthCumulant
        rw [hmean_comp f₁ hc₁, hmean_comp f₂ hc₂, hmean_comp f₃ hc₃, hmean_comp f₄ hc₄]
        simp [μ]
      rw [hcum]
      exact (((hm4_t.sub (h12.mul h34)).sub (h13.mul h24)).sub (h14.mul h23)).const_mul (-1 / 2 : ℝ)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ge_of_tendsto hD_t (Eventually.of_forall fun m =>
        (hK.paired_upper _ _ (hn_pos m) _ _ _ _ _
          (fun _ => hn₁ _) (fun _ => hn₂ _) (fun _ => hn₃ _) (fun _ => hn₄ _)).1)
    · exact le_of_tendsto_of_tendsto hD_t (h12.mul h34) (Eventually.of_forall fun m =>
        (hK.paired_upper _ _ (hn_pos m) _ _ _ _ _
          (fun _ => hn₁ _) (fun _ => hn₂ _) (fun _ => hn₃ _) (fun _ => hn₄ _)).2.1)
    · exact le_of_tendsto_of_tendsto hD_t (h13.mul h24) (Eventually.of_forall fun m =>
        (hK.paired_upper _ _ (hn_pos m) _ _ _ _ _
          (fun _ => hn₁ _) (fun _ => hn₂ _) (fun _ => hn₃ _) (fun _ => hn₄ _)).2.2.1)
    · exact le_of_tendsto_of_tendsto hD_t (h14.mul h23) (Eventually.of_forall fun m =>
        (hK.paired_upper _ _ (hn_pos m) _ _ _ _ _
          (fun _ => hn₁ _) (fun _ => hn₂ _) (fun _ => hn₃ _) (fun _ => hn₄ _)).2.2.2)
  -- Step 2: Use cutTest_L2p_converge
  have hcut_Lp : ∀ (p : ℕ), 1 ≤ p → ∀ f : RealTest,
      MemLp (fun ξ : TemperedField => ξ f) ((2 * p : ℕ) : ENNReal) μ ∧
      Tendsto (fun m : ℕ => ∫ ξ : TemperedField, (ξ f - ξ (cutTest m f)) ^ (2 * p) ∂μ) atTop (𝓝 0) :=
    fun p hp f => cutTest_L2p_converge hKfar hInear hbil hrep_comp hmem_comp hwick_comp p hp f
  -- Step 3: Deduce all 5 global conclusions!
  -- 3a. hmemLp for ALL p : ℕ and f : RealTest
  have hmemLp_all : ∀ (p : ℕ) (f : RealTest), MemLp (fun ξ : TemperedField => ξ f) p μ := by
    intro p f
    by_cases hp : p = 0
    · subst hp; simp [(continuous_eval_const f).aestronglyMeasurable]
    · have h2p := (hcut_Lp p (Nat.pos_of_ne_zero hp) f).1
      exact h2p.mono_exponent (by exact_mod_cast (by omega : p ≤ 2 * p))
  -- 3b. hmean_zero for ALL f : RealTest
  have hmean_all : ∀ f : RealTest, fieldMean S.criticalLaw f = 0 := by
    intro f
    have hL2 := (hcut_Lp 1 le_rfl f).2
    have hdiff_tend : Tendsto (fun m : ℕ => ∫ ξ : TemperedField, (ξ f - ξ (cutTest m f)) ^ 2 ∂μ) atTop (𝓝 0) := by
      simpa using hL2
    have hzero_sq : (fieldMean S.criticalLaw f) ^ 2 ≤ 0 := by
      refine ge_of_tendsto hdiff_tend (Eventually.of_forall fun m => ?_)
      have hdiff_eq : fieldMean S.criticalLaw f = ∫ ξ : TemperedField, (ξ f - ξ (cutTest m f)) ∂μ := by
        unfold fieldMean
        rw [integral_sub ((hmemLp_all 1 f).integrable (by simp)) ((hmemLp_all 1 (cutTest m f)).integrable (by simp)),
          show ∫ ξ, ξ (cutTest m f) ∂μ = 0 from hmean_comp _ (cutTest_hasCompactSupport m f), sub_zero]
      rw [hdiff_eq]
      -- Jensen on probability space μ: (∫ g)^2 ≤ ∫ g^2
      set c := ∫ ξ : TemperedField, (ξ f - ξ (cutTest m f)) ∂μ
      have hg_int : Integrable (fun ξ : TemperedField => ξ f - ξ (cutTest m f)) μ :=
        ((hmemLp_all 1 f).integrable (by simp)).sub ((hmemLp_all 1 (cutTest m f)).integrable (by simp))
      have hg2_int : Integrable (fun ξ : TemperedField => (ξ f - ξ (cutTest m f)) ^ 2) μ :=
        ((hmemLp_all 2 f).sub (hmemLp_all 2 (cutTest m f))).integrable_sq
      have hnn : 0 ≤ ∫ ξ : TemperedField, ((ξ f - ξ (cutTest m f)) - c) ^ 2 ∂μ :=
        integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun ξ : TemperedField => ((ξ f - ξ (cutTest m f)) - c) ^ 2) =
          fun ξ => ((ξ f - ξ (cutTest m f)) ^ 2 - 2 * c * (ξ f - ξ (cutTest m f))) + c ^ 2 := by
        funext ξ; ring
      have h2c : Integrable (fun ξ : TemperedField => 2 * c * (ξ f - ξ (cutTest m f))) μ := hg_int.const_mul _
      have hsub : Integrable (fun ξ : TemperedField => (ξ f - ξ (cutTest m f)) ^ 2 - 2 * c * (ξ f - ξ (cutTest m f))) μ :=
        hg2_int.sub h2c
      rw [hexp, integral_add hsub (integrable_const _), integral_sub hg2_int h2c,
        integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
      linarith
    exact sq_eq_zero_iff.mp (le_antisymm hzero_sq (sq_nonneg _))
  -- 3c. Product convergence: for any d and f : Fin d → RealTest, ∫ ∏ ξ (cutTest m (f j)) → ∫ ∏ ξ (f j)
  have hprod_tend : ∀ (d : ℕ) (f : Fin d → RealTest),
      Tendsto (fun m : ℕ => ∫ ξ : TemperedField, ∏ j : Fin d, ξ (cutTest m (f j)) ∂μ)
        atTop (𝓝 (∫ ξ : TemperedField, ∏ j : Fin d, ξ (f j) ∂μ)) := by
    intro d f
    by_cases hd0 : d = 0
    · subst hd0; simp [tendsto_const_nhds]
    · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
      -- Uniform bound C_d on ∫ (ξ (cutTest m (f j)))^(2d) and ∫ (ξ (f j))^(2d)
      have hL2d_bdd : ∃ C_d : ℝ, 0 ≤ C_d ∧
          (∀ j : Fin d, ∫ ξ, (ξ (f j)) ^ (2 * d) ∂μ ≤ C_d) ∧
          (∀ m : ℕ, ∀ j : Fin d, ∫ ξ, (ξ (cutTest m (f j))) ^ (2 * d) ∂μ ≤ C_d) := by
        have hex_j : ∀ j : Fin d, ∃ B_j : ℝ, 0 ≤ B_j ∧
            ∫ ξ, (ξ (f j)) ^ (2 * d) ∂μ ≤ B_j ∧
            ∀ m : ℕ, ∫ ξ, (ξ (cutTest m (f j))) ^ (2 * d) ∂μ ≤ B_j := by
          intro j
          have ht := (hcut_Lp d hd_pos (f j)).2
          obtain ⟨M_j, hM_j⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
          let S_fin : ℝ := ∑ m ∈ Finset.range M_j, ∫ ξ, (ξ (cutTest m (f j))) ^ (2 * d) ∂μ
          let B_j : ℝ := (2 : ℝ) ^ (2 * d) * (1 + ∫ ξ, (ξ (f j)) ^ (2 * d) ∂μ) + S_fin
          have hI_nn : 0 ≤ ∫ ξ, (ξ (f j)) ^ (2 * d) ∂μ := integral_nonneg fun _ => by rw [pow_mul]; positivity
          have hS_nn : 0 ≤ S_fin := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by rw [pow_mul]; positivity
          refine ⟨B_j, by dsimp [B_j]; positivity, ?_, fun m => ?_⟩
          · have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * d) := one_le_pow₀ (by norm_num)
            dsimp [B_j]; nlinarith
          · by_cases hm : m < M_j
            · have hsingle : ∫ ξ, (ξ (cutTest m (f j))) ^ (2 * d) ∂μ ≤ S_fin :=
                Finset.single_le_sum (f := fun k => ∫ ξ, (ξ (cutTest k (f j))) ^ (2 * d) ∂μ)
                  (fun _ _ => integral_nonneg fun _ => by rw [pow_mul]; positivity) (Finset.mem_range.mpr hm)
              dsimp [B_j]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * d) * (1 + ∫ ξ, (ξ (f j)) ^ (2 * d) ∂μ) by positivity]
            · push Not at hm
              have hdiff_lt : ∫ ξ, (ξ (f j) - ξ (cutTest m (f j))) ^ (2 * d) ∂μ < 1 := by
                have h1 := hM_j m hm
                rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by rw [pow_mul]; positivity)] at h1
                exact h1
              have hpt : ∀ ξ : TemperedField, (ξ (cutTest m (f j))) ^ (2 * d) ≤
                  (2 : ℝ) ^ (2 * d) * ((ξ (f j) - ξ (cutTest m (f j))) ^ (2 * d) + (ξ (f j)) ^ (2 * d)) := fun ξ => by
                have h1 : |ξ (cutTest m (f j))| ≤ 2 * max |ξ (f j) - ξ (cutTest m (f j))| |ξ (f j)| := by
                  have htri := abs_sub_le (ξ (cutTest m (f j))) (ξ (f j)) 0
                  simp only [sub_zero] at htri
                  rw [abs_sub_comm (ξ (cutTest m (f j)))] at htri
                  linarith [le_max_left |ξ (f j) - ξ (cutTest m (f j))| |ξ (f j)|,
                    le_max_right |ξ (f j) - ξ (cutTest m (f j))| |ξ (f j)|]
                have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 (2 * d)
                have heven : ∀ t : ℝ, |t| ^ (2 * d) = t ^ (2 * d) := fun t => by rw [pow_mul, pow_mul, sq_abs]
                rw [heven, mul_pow] at h2
                refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
                rcases le_total |ξ (f j) - ξ (cutTest m (f j))| |ξ (f j)| with hle | hge
                · rw [max_eq_right hle, heven]
                  linarith [show 0 ≤ (ξ (f j) - ξ (cutTest m (f j))) ^ (2 * d) by rw [pow_mul]; positivity]
                · rw [max_eq_left hge, heven]
                  linarith [show 0 ≤ (ξ (f j)) ^ (2 * d) by rw [pow_mul]; positivity]
              have hdiff_int : Integrable (fun ξ : TemperedField => (ξ (f j) - ξ (cutTest m (f j))) ^ (2 * d)) μ := by
                have hmem := (hmemLp_all (2 * d) (f j)).sub (hmemLp_all (2 * d) (cutTest m (f j)))
                have := hmem.integrable_norm_rpow (by exact_mod_cast (by omega : 2 * d ≠ 0)) (ENNReal.natCast_ne_top _)
                refine this.congr (Eventually.of_forall fun ξ => ?_)
                simp only [Pi.sub_apply, Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast,
                  pow_mul, sq_abs]
              have hf_int : Integrable (fun ξ : TemperedField => (ξ (f j)) ^ (2 * d)) μ := by
                have := (hmemLp_all (2 * d) (f j)).integrable_norm_rpow
                  (by exact_mod_cast (by omega : 2 * d ≠ 0)) (ENNReal.natCast_ne_top _)
                refine this.congr (Eventually.of_forall fun ξ => ?_)
                simp only [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast, pow_mul, sq_abs]
              have hadd_int : Integrable (fun ξ : TemperedField =>
                  (ξ (f j) - ξ (cutTest m (f j))) ^ (2 * d) + (ξ (f j)) ^ (2 * d)) μ :=
                hdiff_int.add hf_int
              have hle := integral_mono (hmem_comp d (cutTest m (f j)) (cutTest_hasCompactSupport m (f j)))
                (hadd_int.const_mul _) hpt
              rw [integral_const_mul, integral_add hdiff_int hf_int] at hle
              dsimp [B_j]
              have : (2 : ℝ) ^ (2 * d) * ((∫ ξ, (ξ (f j) - ξ (cutTest m (f j))) ^ (2 * d) ∂μ) +
                  ∫ ξ, (ξ (f j)) ^ (2 * d) ∂μ) ≤
                  (2 : ℝ) ^ (2 * d) * (1 + ∫ ξ, (ξ (f j)) ^ (2 * d) ∂μ) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              linarith
        choose B_fn hB_fn using hex_j
        refine ⟨∑ j : Fin d, B_fn j, Finset.sum_nonneg fun j _ => (hB_fn j).1,
          fun j => (hB_fn j).2.1.trans (Finset.single_le_sum (fun j' _ => (hB_fn j').1) (Finset.mem_univ j)),
          fun m j => ((hB_fn j).2.2 m).trans (Finset.single_le_sum (fun j' _ => (hB_fn j').1) (Finset.mem_univ j))⟩
      obtain ⟨C_d, hCd_nn, hf_Cd, hcut_Cd⟩ := hL2d_bdd
      rw [Metric.tendsto_atTop]
      intro ε hε
      let L_d : ℝ := (d : ℝ) * Real.sqrt (1 + (d : ℝ) * C_d)
      let δ : ℝ := ε / (2 * (L_d + 1))
      have hδ : 0 < δ := by dsimp [δ, L_d]; positivity
      have hex_M : ∀ r : Fin d, ∃ M : ℕ, ∀ m, M ≤ m →
          ∫ ξ, (ξ (f r) - ξ (cutTest m (f r))) ^ 2 ∂μ ≤ δ ^ 2 := fun r => by
        have ht : Tendsto (fun m : ℕ => ∫ ξ, (ξ (f r) - ξ (cutTest m (f r))) ^ 2 ∂μ) atTop (𝓝 0) := by
          simpa using (hcut_Lp 1 le_rfl (f r)).2
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ht (δ ^ 2) (sq_pos_of_pos hδ)
        refine ⟨M, fun m hm => ?_⟩
        have h1 := hM m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
        exact h1.le
      choose M_fn hM_fn using hex_M
      refine ⟨Finset.univ.sup M_fn, fun m hm => ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have habs := abs_integral_prod_sub_prod_le (μ := μ) (C₂ := 1) (C_d := C_d) (δ := δ)
        zero_le_one hCd_nn hδ.le
        (fun j => (continuous_eval_const (f j)).aestronglyMeasurable)
        (fun j => (continuous_eval_const (cutTest m (f j))).aestronglyMeasurable)
        (fun r => ((hmemLp_all 2 (f r)).sub (hmemLp_all 2 (cutTest m (f r)))).integrable_sq)
        (fun r => by rw [one_mul]; exact hM_fn r m (le_trans (Finset.le_sup (Finset.mem_univ r)) hm))
        (fun j => by
          have := (hmemLp_all (2 * d) (f j)).integrable_norm_rpow
            (by exact_mod_cast (by omega : 2 * d ≠ 0)) (ENNReal.natCast_ne_top _)
          refine this.congr (Eventually.of_forall fun ξ => ?_)
          simp only [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast, pow_mul, sq_abs])
        (fun j => hmem_comp d (cutTest m (f j)) (cutTest_hasCompactSupport m (f j)))
        hf_Cd (hcut_Cd m)
      rw [Real.sqrt_one, mul_one] at habs
      have hlt : L_d * δ < ε := by
        dsimp [δ]
        have hLnn : 0 ≤ L_d := by dsimp [L_d]; positivity
        calc L_d * (ε / (2 * (L_d + 1))) = (L_d / (L_d + 1)) * (ε / 2) := by field_simp
          _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) (by positivity)
          _ < ε := by linarith
      exact lt_of_le_of_lt habs hlt
  -- 3d. Covariance convergence + RepresentsCovDensity for ALL f, h : RealTest
  have hcov_tend : ∀ f h : RealTest,
      Tendsto (fun m : ℕ => fieldCov S.criticalLaw (cutTest m f) (cutTest m h))
        atTop (𝓝 (fieldCov S.criticalLaw f h)) := by
    intro f h
    have h1 := hprod_tend 2 (fun i => if i = 0 then f else h)
    have hlhs : ∀ m, ∫ ξ, (∏ i : Fin 2, ξ (cutTest m (if i = 0 then f else h))) ∂μ =
        fieldCov S.criticalLaw (cutTest m f) (cutTest m h) := fun m => by
      unfold fieldCov
      rw [hmean_all (cutTest m f), hmean_all (cutTest m h)]
      simp_rw [Fin.prod_univ_two]
      simp [μ]
    have hrhs : ∫ ξ, (∏ i : Fin 2, ξ (if i = 0 then f else h)) ∂μ = fieldCov S.criticalLaw f h := by
      unfold fieldCov
      rw [hmean_all f, hmean_all h]
      simp_rw [Fin.prod_univ_two]
      simp [μ]
    simpa only [hlhs, hrhs] using h1
  have hrep_all : RepresentsCovDensity S.criticalLaw G := by
    refine ⟨hG_loc, fun f h => ?_⟩
    have ht_cov := hcov_tend f h
    have ht_int : Tendsto (fun m : ℕ =>
        ∫ x : E3, ∫ y : E3, cutTest m f x * cutTest m h y * G (x - y))
        atTop (𝓝 (∫ x : E3, ∫ y : E3, f x * h y * G (x - y))) := by
      have hprod_f := (hbil f h).1
      have hprod_abs := (hbil f h).2.1
      have hprod_m : ∀ m : ℕ, Integrable (fun p : E3 × E3 =>
          cutTest m f p.1 * cutTest m h p.2 * G (p.1 - p.2)) (volume.prod volume) :=
        fun m => (hbil (cutTest m f) (cutTest m h)).1
      have hqmp_diff : QuasiMeasurePreserving (fun p : E3 × E3 => p.1 - p.2) (volume.prod volume) volume :=
        Measure.quasiMeasurePreserving_fst.comp
          (MeasureTheory.measurePreserving_sub_prod volume volume).quasiMeasurePreserving
      have hdom_tend : Tendsto (fun m : ℕ =>
          ∫ p : E3 × E3, cutTest m f p.1 * cutTest m h p.2 * G (p.1 - p.2) ∂(volume.prod volume))
          atTop (𝓝 (∫ p : E3 × E3, f p.1 * h p.2 * G (p.1 - p.2) ∂(volume.prod volume))) := by
        refine tendsto_integral_of_dominated_convergence
          (fun p : E3 × E3 => |f p.1| * |h p.2| * G (p.1 - p.2))
          (fun m => (hprod_m m).aestronglyMeasurable) hprod_abs ?_ ?_
        · intro m
          filter_upwards [hqmp_diff.ae hG_nn] with p hp
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp]
          have h1 : |cutTest m f p.1| ≤ |f p.1| := by
            rw [cutTest_apply, abs_mul, abs_of_nonneg (stdBump12.nonneg' _)]
            exact mul_le_of_le_one_left (abs_nonneg _) stdBump12.le_one
          have h2 : |cutTest m h p.2| ≤ |h p.2| := by
            rw [cutTest_apply, abs_mul, abs_of_nonneg (stdBump12.nonneg' _)]
            exact mul_le_of_le_one_left (abs_nonneg _) stdBump12.le_one
          exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)) hp
        · refine Eventually.of_forall fun p => ?_
          refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (max ‖p.1‖ ‖p.2‖)) fun m hm => ?_
          have hm1 : ‖p.1‖ ≤ (m : ℝ) + 1 := by
            have := Nat.le_ceil (max ‖p.1‖ ‖p.2‖)
            have : (Nat.ceil (max ‖p.1‖ ‖p.2‖) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
            linarith [le_max_left ‖p.1‖ ‖p.2‖]
          have hm2 : ‖p.2‖ ≤ (m : ℝ) + 1 := by
            have := Nat.le_ceil (max ‖p.1‖ ‖p.2‖)
            have : (Nat.ceil (max ‖p.1‖ ‖p.2‖) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
            linarith [le_max_right ‖p.1‖ ‖p.2‖]
          rw [cutTest_eq_self_of_norm_le hm1, cutTest_eq_self_of_norm_le hm2]
      simp_rw [integral_prod _ (hprod_m _)] at hdom_tend
      rwa [integral_prod _ hprod_f] at hdom_tend
    have hsame : ∀ m : ℕ, fieldCov S.criticalLaw (cutTest m f) (cutTest m h) =
        ∫ x : E3, ∫ y : E3, cutTest m f x * cutTest m h y * G (x - y) := fun m =>
      hrep_comp _ _ (cutTest_hasCompactSupport m f) (cutTest_hasCompactSupport m h)
    simp_rw [hsame] at ht_cov
    exact tendsto_nhds_unique ht_cov ht_int
  -- 3e. Global Wick and paired upper bounds via cutTest
  have hwick_all : ∀ (p : ℕ) (f : RealTest), (∀ x : E3, 0 ≤ f x) →
      ∫ ξ : TemperedField, (ξ f) ^ (2 * p) ∂μ ≤
        (Nat.doubleFactorial (2 * p - 1) : ℝ) * (fieldVar S.criticalLaw f) ^ p := by
    intro p f hfnn
    have h2p : Tendsto (fun m : ℕ => ∫ ξ, (ξ (cutTest m f)) ^ (2 * p) ∂μ)
        atTop (𝓝 (∫ ξ, (ξ f) ^ (2 * p) ∂μ)) := by
      simpa [Finset.prod_const] using hprod_tend (2 * p) (fun _ => f)
    have hvar : Tendsto (fun m : ℕ => fieldVar S.criticalLaw (cutTest m f))
        atTop (𝓝 (fieldVar S.criticalLaw f)) := hcov_tend f f
    refine le_of_tendsto_of_tendsto h2p ((hvar.pow p).const_mul _) (Eventually.of_forall fun m => ?_)
    exact hwick_comp p (cutTest m f) (cutTest_hasCompactSupport m f)
      (fun x => by rw [cutTest_apply]; exact mul_nonneg (stdBump12.nonneg' _) (hfnn x))
  have hpaired_all : ∀ f₁ f₂ f₃ f₄ : RealTest,
      (∀ x, 0 ≤ f₁ x) → (∀ x, 0 ≤ f₂ x) → (∀ x, 0 ≤ f₃ x) → (∀ x, 0 ≤ f₄ x) →
      let D := (-1 / 2 : ℝ) * fieldFourthCumulant S.criticalLaw f₁ f₂ f₃ f₄
      0 ≤ D ∧
      D ≤ fieldCov S.criticalLaw f₁ f₂ * fieldCov S.criticalLaw f₃ f₄ ∧
      D ≤ fieldCov S.criticalLaw f₁ f₃ * fieldCov S.criticalLaw f₂ f₄ ∧
      D ≤ fieldCov S.criticalLaw f₁ f₄ * fieldCov S.criticalLaw f₂ f₃ := by
    intro f₁ f₂ f₃ f₄ hn₁ hn₂ hn₃ hn₄
    have hm4 : Tendsto (fun m : ℕ => ∫ ξ, ξ (cutTest m f₁) * ξ (cutTest m f₂) *
        ξ (cutTest m f₃) * ξ (cutTest m f₄) ∂μ)
        atTop (𝓝 (∫ ξ, ξ f₁ * ξ f₂ * ξ f₃ * ξ f₄ ∂μ)) := by
      have h := hprod_tend 4 (fun i =>
        match i with | ⟨0, _⟩ => f₁ | ⟨1, _⟩ => f₂ | ⟨2, _⟩ => f₃ | ⟨3, _⟩ => f₄)
      simpa only [Fin.prod_univ_four, mul_assoc] using h
    have h12 := hcov_tend f₁ f₂
    have h34 := hcov_tend f₃ f₄
    have h13 := hcov_tend f₁ f₃
    have h24 := hcov_tend f₂ f₄
    have h14 := hcov_tend f₁ f₄
    have h23 := hcov_tend f₂ f₃
    have hD_t : Tendsto (fun m : ℕ =>
        (-1 / 2 : ℝ) * fieldFourthCumulant S.criticalLaw
          (cutTest m f₁) (cutTest m f₂) (cutTest m f₃) (cutTest m f₄))
        atTop (𝓝 ((-1 / 2 : ℝ) * fieldFourthCumulant S.criticalLaw f₁ f₂ f₃ f₄)) := by
      have hcum : ∀ a b c d : RealTest,
          fieldFourthCumulant S.criticalLaw a b c d =
          (∫ ξ, ξ a * ξ b * ξ c * ξ d ∂μ) -
          fieldCov S.criticalLaw a b * fieldCov S.criticalLaw c d -
          fieldCov S.criticalLaw a c * fieldCov S.criticalLaw b d -
          fieldCov S.criticalLaw a d * fieldCov S.criticalLaw b c := fun a b c d => by
        unfold fieldFourthCumulant
        rw [hmean_all a, hmean_all b, hmean_all c, hmean_all d]; simp [μ]
      simp_rw [hcum]
      exact (((hm4.sub (h12.mul h34)).sub (h13.mul h24)).sub (h14.mul h23)).const_mul (-1 / 2 : ℝ)
    have hnn_cut : ∀ (m : ℕ) (f : RealTest), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ cutTest m f x :=
      fun m f hf x => by rw [cutTest_apply]; exact mul_nonneg (stdBump12.nonneg' _) (hf x)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ge_of_tendsto hD_t (Eventually.of_forall fun m =>
        (hpaired_comp _ _ _ _ (cutTest_hasCompactSupport m f₁) (cutTest_hasCompactSupport m f₂)
          (cutTest_hasCompactSupport m f₃) (cutTest_hasCompactSupport m f₄)
          (hnn_cut m f₁ hn₁) (hnn_cut m f₂ hn₂) (hnn_cut m f₃ hn₃) (hnn_cut m f₄ hn₄)).1)
    · exact le_of_tendsto_of_tendsto hD_t (h12.mul h34) (Eventually.of_forall fun m =>
        (hpaired_comp _ _ _ _ (cutTest_hasCompactSupport m f₁) (cutTest_hasCompactSupport m f₂)
          (cutTest_hasCompactSupport m f₃) (cutTest_hasCompactSupport m f₄)
          (hnn_cut m f₁ hn₁) (hnn_cut m f₂ hn₂) (hnn_cut m f₃ hn₃) (hnn_cut m f₄ hn₄)).2.1)
    · exact le_of_tendsto_of_tendsto hD_t (h13.mul h24) (Eventually.of_forall fun m =>
        (hpaired_comp _ _ _ _ (cutTest_hasCompactSupport m f₁) (cutTest_hasCompactSupport m f₂)
          (cutTest_hasCompactSupport m f₃) (cutTest_hasCompactSupport m f₄)
          (hnn_cut m f₁ hn₁) (hnn_cut m f₂ hn₂) (hnn_cut m f₃ hn₃) (hnn_cut m f₄ hn₄)).2.2.1)
    · exact le_of_tendsto_of_tendsto hD_t (h14.mul h23) (Eventually.of_forall fun m =>
        (hpaired_comp _ _ _ _ (cutTest_hasCompactSupport m f₁) (cutTest_hasCompactSupport m f₂)
          (cutTest_hasCompactSupport m f₃) (cutTest_hasCompactSupport m f₄)
          (hnn_cut m f₁ hn₁) (hnn_cut m f₂ hn₂) (hnn_cut m f₃ hn₃) (hnn_cut m f₄ hn₄)).2.2.2)
  exact ⟨hrep_all, hmean_all, hmemLp_all, hwick_all, hpaired_all⟩

/-- Main Step 1 theorem: constructs `Step1Result S` from `[Z]`, `[K]`, `[H]`, `[G]`. -/
theorem step1_transfer
    (S : Phi4Setup)
    (hZ : ZhaoInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S) :
    Nonempty (Step1Result S) := by
  obtain ⟨G, k_seq, n_seq, hk_mono, hn_mono, hn_pos,
    hG_memLp, hG_loc, hweak_G, hA_tend, hdiag, hrep_comp⟩ :=
    exists_weak_L2_limit_G S hZ hH hG
  obtain ⟨hA_pos, hG_nn, hA_short, hrough, hG_comp, hV_comp, hupper_power⟩ :=
    stageC_bounds hZ hn_mono hn_pos hG_memLp (fun M ψ hψ => (hweak_G M ψ hψ).1) hA_tend hrep_comp
  have hmem_comp : ∀ (p : ℕ) (f : RealTest), HasCompactSupport (f : E3 → ℝ) →
      Integrable (fun ξ : TemperedField => (ξ f) ^ (2 * p)) S.criticalLaw.toMeasure := by
    intro p f hf
    obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_closedBall (0 : E3)
    let R : ℝ := max r 1
    have hR : 1 ≤ R := le_max_right _ _
    have hfR : tsupport (f : E3 → ℝ) ⊆ cube R := hr.trans fun x hx => by
      change supNorm x ≤ R
      exact (Analysis3D.supNorm_le_norm x).trans
        ((by simpa [Metric.mem_closedBall, dist_zero_right] using hx : ‖x‖ ≤ r).trans (le_max_left _ _))
    exact (criticalLaw_smear_L2p_bound S hZ hH hG hR (apply_nonneg _ _) p f hf hfR
      (realTest_abs_le f)).1
  obtain ⟨hrep, hmean_zero, hmemLp, hwick_cont, hpaired_upper_cont⟩ :=
    extend_to_all_realTest hK hH hn_pos hG_loc hG_nn
      ⟨hZ.c_Z, hZ.C_Z, hZ.hc_Z, hZ.hC_Z, hA_short⟩
      ⟨hZ.c_Z, hZ.C_Z, hZ.hc_Z, hZ.hC_Z, hrough⟩
      hG_comp hdiag hrep_comp hmem_comp
  exact ⟨{
    G := G
    hrep := hrep
    hmean_zero := hmean_zero
    hmemLp := hmemLp
    hA_pos := hA_pos
    hG_nonneg_ae := hG_nn
    hA_short := ⟨hZ.c_Z, hZ.C_Z, hZ.hc_Z, hZ.hC_Z, hA_short⟩
    hrough := ⟨hZ.c_Z, hZ.C_Z, hZ.hc_Z, hZ.hC_Z, hrough⟩
    hG_comp := hG_comp
    hV_comp := hV_comp
    hupper_power := hupper_power
    hwick_cont := hwick_cont
    hpaired_upper_cont := hpaired_upper_cont
    hlattice_diag := ⟨k_seq, n_seq, hk_mono.tendsto_atTop, hn_mono.tendsto_atTop,
      hn_pos, hA_tend, hdiag⟩
  }⟩

/-- Uniqueness of the covariance density `G` a.e. and hence equality of `cubeAverage G r`
for any two `G₁, G₂` representing `S.criticalLaw`. -/
theorem cubeAverage_eq_of_representsCovDensity
    {μ : FieldLaw} {G₁ G₂ : E3 → ℝ}
    (h₁ : RepresentsCovDensity μ G₁) (h₂ : RepresentsCovDensity μ G₂) :
    (∀ᵐ x : E3 ∂volume, G₁ x = G₂ x) ∧ ∀ r : ℝ, cubeAverage G₁ r = cubeAverage G₂ r := by
  have hae : ∀ᵐ x : E3 ∂volume, G₁ x = G₂ x :=
    Phi4Critical.Proofs.Analysis3D.ae_eq_of_double_integral_eq h₁.1 h₂.1
      fun f h _ _ => (h₁.2 f h).symm.trans (h₂.2 f h)
  refine ⟨hae, fun r => ?_⟩
  unfold cubeAverage
  congr 1
  exact setIntegral_congr_ae (Phi4Critical.Proofs.Analysis3D.cube_measurableSet r)
    (hae.mono fun x hx _ => hx)

end Phi4Critical.Proofs.Step1Transfer
end
