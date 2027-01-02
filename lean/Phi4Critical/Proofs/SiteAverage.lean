-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Phi4Critical.Model
public import Phi4Critical.Proofs.SiteCounting
public import Phi4Critical.Proofs.SiteTorus
public import Phi4Critical.Proofs.Analysis3D
public import Phi4Critical.Proofs.LatticeBasics

/-!
# Comparing lattice sums and integrals of the cell extension

Every cell intersecting Q_r has center in Q_(2r) for r at least the mesh.
For the lower bound, the critical pair on Q_r dominates the lattice average
at radius 2r by the pointwise and rough bounds. Thus the cube comparison
does not require a separate small-radius boundary argument.
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Proofs.SiteAverage

open Filter MeasureTheory Set Phi4Critical.Model
open Phi4Critical.Proofs.Analysis3D Phi4Critical.Proofs.LatticeBasics
open scoped Topology BigOperators

variable {S : Phi4Data} {n : ℕ}

private lemma radius_le (x : E3) (i : Fin 3) : |x i| ≤ supNorm x := by
  unfold supNorm
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private lemma round_radii (n : ℕ) (x : E3) :
    let y := gridPoint n (roundedIndex n x)
    supNorm y ≤ supNorm x + mesh n ∧ supNorm x ≤ supNorm y + mesh n := by
  intro y
  have ha := mesh_pos n
  have he (i : Fin 3) : |x i - y i| ≤ mesh n := by
    have h := mul_le_mul_of_nonneg_left (abs_sub_round (x i / mesh n)) ha.le
    rw [← abs_of_pos ha, ← abs_mul] at h
    simp only [abs_of_pos ha, mul_sub, mul_div_cancel₀ _ ha.ne'] at h
    change |x i - mesh n * (round (x i / mesh n) : ℝ)| ≤ _
    exact h.trans (by linarith)
  have hi (i : Fin 3) : |y i| ≤ supNorm x + mesh n ∧ |x i| ≤ supNorm y + mesh n := by
    have h1 := abs_sub_abs_le_abs_sub (x i) (y i)
    have h2 := abs_sub_abs_le_abs_sub (y i) (x i)
    rw [abs_sub_comm] at h2
    constructor <;> linarith [he i, radius_le x i, radius_le y i]
  exact ⟨max_le (hi 0).1 (max_le (hi 1).1 (hi 2).1),
    max_le (hi 0).2 (max_le (hi 1).2 (hi 2).2)⟩

private lemma window_sub (n : ℕ) {r : ℝ} (hr : mesh n ≤ r) :
    cube r ⊆ siteWindow n (2*r) := by
  intro x hx
  exact (round_radii n x).1.trans (by linarith [show supNorm x ≤ r from hx])

private lemma clamped (n : ℕ) (x : E3) :
    let t := max (supNorm (gridPoint n (roundedIndex n x))) (mesh n)
    let r := max (supNorm x) (mesh n)
    t ≤ 2*r ∧ r ≤ 2*t := by
  intro t r
  obtain ⟨h1,h2⟩ := round_radii n x
  have h3 : mesh n ≤ r := le_max_right _ _
  have h4 : mesh n ≤ t := le_max_right _ _
  have h5 : supNorm x ≤ r := le_max_left _ _
  have h6 : supNorm (gridPoint n (roundedIndex n x)) ≤ t := le_max_left _ _
  exact ⟨max_le (by linarith) (by linarith [mesh_pos n]),
    max_le (by linarith) (by linarith [mesh_pos n])⟩

private lemma avg_pos (z : ZhaoSiteInputs S) (hn : 1 ≤ n) {r : ℝ} (hr : mesh n ≤ r) :
    0 < siteAverage S n r := (z.rough n hn r r hr le_rfl).1

private lemma nonneg (z : ZhaoSiteInputs S) (hn : 1 ≤ n) (x : E3) : 0 ≤ S.G_a_cell n x :=
  (mul_pos z.hc (avg_pos z hn (le_max_right _ _))).le.trans (z.pair n hn (roundedIndex n x)).1

private def ratio (z : ZhaoSiteInputs S) := max z.c⁻¹ (z.C * 2 ^ ((3 : ℝ)/2))

private lemma ratio_pos (z : ZhaoSiteInputs S) : 0 < ratio z :=
  (inv_pos.mpr z.hc).trans_le (le_max_left _ _)

private lemma compare (z : ZhaoSiteInputs S) (hn : 1 ≤ n) {s r : ℝ}
    (hs : mesh n ≤ s) (hr : mesh n ≤ r) (hrs : r ≤ 2*s) :
    siteAverage S n s ≤ ratio z * siteAverage S n r := by
  have hs0 := (mesh_pos _).trans_le hs
  have hr0 := (mesh_pos _).trans_le hr
  have har := avg_pos z hn hr
  rcases le_total s r with h | h
  · apply (div_le_iff₀ har).mp
    refine (z.rough n hn s r hs h).2.2.trans (le_trans ?_ (le_max_right _ _))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      ((div_le_iff₀ hs0).mpr hrs) (by norm_num)) z.hC.le
  · have hlow := (z.rough n hn r s hr h).2.1
    have hc : z.c ≤ siteAverage S n r / siteAverage S n s :=
      (le_mul_of_one_le_right z.hc.le ((one_le_div hr0).mpr h)).trans hlow
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) har.le)
    exact (le_inv_mul_iff₀ z.hc).mpr ((le_div_iff₀ (avg_pos z hn hs)).mp hc)

open Phi4Critical.Proofs.SiteCounting Phi4Critical.Proofs.SiteTorus

private lemma site_mean (S : Phi4Data) {r : ℝ} (hr : mesh n ≤ r) :
    (∫ x in siteWindow n r, S.G_a_cell n x) = r^3 * siteAverage S n r := by
  have hr0 := (mesh_pos _).trans_le hr
  unfold siteAverage Phi4Data.G_a_cell
  rw [siteSum_eq_integral, inv_pow, mul_inv_cancel_left₀ (by positivity)]

private lemma integrable_pair (z : ZhaoSiteInputs S) (hn : 1 ≤ n) {r : ℝ} (hr : mesh n ≤ r) :
    IntegrableOn (S.G_a_cell n) (siteWindow n r) := by
  by_contra h
  have hr0 := (mesh_pos _).trans_le hr
  have he := site_mean S hr
  rw [integral_undef h] at he
  exact (mul_pos (pow_pos hr0 3) (avg_pos z hn hr)).ne he

private lemma average_bounds (z : ZhaoSiteInputs S) (hn : 1 ≤ n) {r : ℝ} (hr : mesh n ≤ r) :
    8 * z.c ^ 2 * siteAverage S n (2*r) ≤ S.A_a n r ∧
    S.A_a n r ≤ 8 * siteAverage S n (2*r) := by
  have hr0 := (mesh_pos _).trans_le hr
  have hr2 : mesh n ≤ 2*r := by linarith
  have ha := avg_pos z hn hr2
  have hi := integrable_pair z hn hr2
  have hsub := window_sub n hr
  have hmean : S.A_a n r = (∫ x in cube r, S.G_a_cell n x) / r^3 := by
    unfold Phi4Data.A_a cubeAverage
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le,
      Real.rpow_natCast, div_eq_mul_inv, mul_comm]
  rw [hmean]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have hlow (x : E3) (hx : x ∈ cube r) : z.c ^ 2 * siteAverage S n (2*r) ≤ S.G_a_cell n x := by
      let t := max (supNorm (gridPoint n (roundedIndex n x))) (mesh n)
      have ht : mesh n ≤ t := le_max_right _ _
      have ht2 : t ≤ 2*r := max_le (hsub hx) hr2
      have hrough := (z.rough n hn t (2*r) ht ht2).2.1
      have hrat : 1 ≤ 2*r/t := (one_le_div ((mesh_pos n).trans_le ht)).mpr ht2
      have hlt := (le_div_iff₀ ha).mp ((le_mul_of_one_le_right z.hc.le hrat).trans hrough)
      rw [sq, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hlt z.hc.le).trans (z.pair n hn (roundedIndex n x)).1
    have hvol : volume.real (cube r) = (2*r)^3 := by
      rw [measureReal_def, cube_volume hr0.le, ENNReal.toReal_ofReal (by positivity)]
    have hfin : IsFiniteMeasure (volume.restrict (cube r)) :=
      ⟨by rw [Measure.restrict_apply_univ, cube_volume hr0.le]; exact ENNReal.ofReal_lt_top⟩
    have hmono := setIntegral_mono_on (integrable_const (z.c ^ 2 * siteAverage S n (2*r)))
      (hi.mono_set hsub) (cube_measurableSet r) hlow
    rw [setIntegral_const, hvol, smul_eq_mul] at hmono
    exact le_trans (by ring_nf; exact le_rfl) hmono
  · rw [div_le_iff₀ (by positivity)]
    have hu := setIntegral_mono_set hi (Eventually.of_forall (nonneg z hn)) (Eventually.of_forall hsub)
    rw [site_mean S hr2] at hu
    exact hu.trans_eq (by ring)


private def factor (z : ZhaoSiteInputs S) :=
  max 1 (max (8 * ratio z) (ratio z / (8 * z.c^2)))

private lemma hfactor (z : ZhaoSiteInputs S) : 1 ≤ factor z := le_max_left _ _

private lemma hratio (z : ZhaoSiteInputs S) : ratio z ≤ factor z :=
  (show ratio z ≤ 8 * ratio z by linarith [ratio_pos z]).trans
    ((le_max_left _ _).trans (le_max_right _ _))

private lemma comparable (z : ZhaoSiteInputs S) (hn : 1 ≤ n) {r : ℝ} (hr : mesh n ≤ r) :
    0 < S.A_a n r ∧ S.A_a n r ≤ factor z * siteAverage S n r ∧
      siteAverage S n r ≤ factor z * S.A_a n r := by
  have hr0 := (mesh_pos _).trans_le hr
  have hr2 : mesh n ≤ 2*r := by linarith
  have hz := z.hc
  have hD := ratio_pos z
  obtain ⟨h1, h2⟩ := average_bounds z hn hr
  have hpos : 0 < S.A_a n r :=
    (mul_pos (by positivity) (avg_pos z hn hr2)).trans_le h1
  refine ⟨hpos, h2.trans ?_, ?_⟩
  · calc
      _ ≤ 8 * (ratio z * siteAverage S n r) :=
        mul_le_mul_of_nonneg_left (compare z hn hr2 hr (by linarith)) (by norm_num)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (avg_pos z hn hr).le
  · calc
      _ ≤ ratio z * siteAverage S n (2*r) := compare z hn hr hr2 le_rfl
      _ = (ratio z / (8*z.c^2)) * (8*z.c^2 * siteAverage S n (2*r)) := by field_simp
      _ ≤ _ := mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) h1
        (mul_pos (by positivity) (avg_pos z hn hr2)).le (zero_le_one.trans (hfactor z))

private lemma square_integrable (z : ZhaoSiteInputs S) (hn : 1 ≤ n) {r : ℝ} (hr : mesh n ≤ r) :
    IntegrableOn (fun x => S.G_a_cell n x ^ 2) (siteWindow n r) := by
  have hi := integrable_pair z hn hr
  let M := z.C * (ratio z * siteAverage S n (mesh n))
  refine (hi.const_mul M).mono' (hi.aestronglyMeasurable.pow 2) (Eventually.of_forall fun x => ?_)
  have hpos := nonneg z hn x
  change ‖S.G_a_cell n x ^ 2‖ ≤ M * S.G_a_cell n x
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  apply mul_le_mul_of_nonneg_right _ hpos
  refine (z.pair n hn (roundedIndex n x)).2.trans (mul_le_mul_of_nonneg_left ?_ z.hC.le)
  exact compare z hn (le_max_right _ _) le_rfl
    (by linarith [mesh_pos n, le_max_right (supNorm (gridPoint n (roundedIndex n x))) (mesh n)])

private lemma bubble_bound (z : ZhaoSiteInputs S) (hn : 1 ≤ n) {R : ℝ} (hR : 1 ≤ R) :
    (∫ x in cube R, (S.G_a_cell n x)^2) + (12*S.lam)⁻¹ ≤
      (8 * z.C * (factor z ^ 2)^2) * R^3 * S.A_a n R ^ 2 := by
  have ha : mesh n ≤ 1 := by unfold mesh; exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hr := ha.trans hR
  have hr2 : mesh n ≤ 2*R := by linarith
  have hpos := zero_lt_one.trans_le hR
  have hz := z.hC
  have hd := zero_lt_one.trans_le (hfactor z)
  have h1 := setIntegral_mono_set (square_integrable z hn hr2)
    (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall (window_sub n hr))
  have hb := z.bubble n hn (2*R) (by linarith)
  rw [siteSum_eq_integral] at hb
  have h2 : siteAverage S n (2*R) ≤ factor z ^ 2 * S.A_a n R := by
    rw [sq, mul_assoc]
    exact (compare z hn hr2 hr (by linarith)).trans
      (mul_le_mul (hratio z) (comparable z hn hr).2.2 (avg_pos z hn hr).le hd.le)
  calc
    _ ≤ z.C * (2*R)^3 * siteAverage S n (2*R)^2 := (add_le_add_left h1 _).trans hb
    _ ≤ z.C * (2*R)^3 * (factor z ^ 2 * S.A_a n R)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (avg_pos z hn hr2).le h2 _) (by positivity)
    _ = _ := by ring

private lemma pair_bounds (z : ZhaoSiteInputs S) (hn : 1 ≤ n) (x : E3) :
    let r := max (supNorm x) (mesh n)
    z.c / factor z ^ 2 * S.A_a n r ≤ S.G_a_cell n x ∧
      S.G_a_cell n x ≤ z.C * factor z ^ 2 * S.A_a n r := by
  intro r
  let t := max (supNorm (gridPoint n (roundedIndex n x))) (mesh n)
  have ht : mesh n ≤ t := le_max_right _ _
  have hr : mesh n ≤ r := le_max_right _ _
  have hd := zero_lt_one.trans_le (hfactor z)
  obtain ⟨htr,hrt⟩ := clamped n x
  obtain ⟨_,hu,hl⟩ := comparable z hn hr
  have h1 : S.A_a n r ≤ factor z ^ 2 * siteAverage S n t := by
    rw [sq, mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left ((compare z hn hr ht htr).trans
      (mul_le_mul_of_nonneg_right (hratio z) (avg_pos z hn ht).le)) hd.le)
  have h2 : siteAverage S n t ≤ factor z ^ 2 * S.A_a n r := by
    rw [sq, mul_assoc]
    exact (compare z hn ht hr hrt).trans (mul_le_mul (hratio z) hl (avg_pos z hn hr).le hd.le)
  constructor
  · calc
      _ ≤ z.c / factor z ^ 2 * (factor z ^ 2 * siteAverage S n t) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg z.hc.le (sq_nonneg _))
      _ = z.c * siteAverage S n t := by field_simp
      _ ≤ _ := (z.pair n hn (roundedIndex n x)).1
  · rw [mul_assoc]
    exact (z.pair n hn (roundedIndex n x)).2.trans (mul_le_mul_of_nonneg_left h2 z.hC.le)


private lemma small_bounds (z : ZhaoSiteInputs S) (hn : 1 ≤ n) {r : ℝ}
    (hr : mesh n ≤ r) (hr1 : r ≤ 1) :
    z.c / factor z ^ 2 * r⁻¹ ≤ S.A_a n r ∧ S.A_a n r ≤ z.C * factor z ^ 2 * r⁻¹ := by
  have hd := hfactor z
  have hpos := (mesh_pos n).trans_le hr
  have hds : factor z ≤ factor z ^ 2 := le_self_pow₀ hd (by decide)
  obtain ⟨ha, hu, hl⟩ := comparable z hn hr
  obtain ⟨h1,h2⟩ := z.small n hn r hr hr1
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (S.A_a n r)]
    exact h1.trans (hl.trans (mul_le_mul_of_nonneg_right hds ha.le))
  · rw [mul_comm z.C, mul_assoc]
    exact hu.trans (mul_le_mul hds h2 (avg_pos z hn hr).le (sq_nonneg _))

private lemma rough_bounds (z : ZhaoSiteInputs S) (hn : 1 ≤ n) {s R : ℝ}
    (hs : mesh n ≤ s) (hsR : s ≤ R) :
    0 < S.A_a n R ∧ z.c / factor z ^ 2 * (R/s) ≤ S.A_a n s / S.A_a n R ∧
    S.A_a n s / S.A_a n R ≤ z.C * factor z ^ 2 * (R/s)^((3:ℝ)/2) := by
  have hd := zero_lt_one.trans_le (hfactor z)
  have hs0 := (mesh_pos n).trans_le hs
  have hR := hs0.trans_le hsR
  have hc := z.hc
  have hz := z.hC
  obtain ⟨ha, hu, hl⟩ := comparable z hn hs
  obtain ⟨hA, hU, hL⟩ := comparable z hn (hs.trans hsR)
  obtain ⟨hpos, lo, up⟩ := z.rough n hn s R hs hsR
  refine ⟨hA, (le_div_iff₀ hA).mpr ?_, (div_le_iff₀ hA).mpr ?_⟩
  · calc
      _ ≤ z.c / factor z ^ 2 * (R/s) * (factor z * siteAverage S n R) :=
        mul_le_mul_of_nonneg_left hU (by positivity)
      _ = (z.c * (R/s) * siteAverage S n R) / factor z := by field_simp
      _ ≤ _ := (div_le_iff₀ hd).mpr (by rw [mul_comm (S.A_a n s)]; exact ((le_div_iff₀ hpos).mp lo).trans hl)
  · calc
      _ ≤ factor z * siteAverage S n s := hu
      _ ≤ factor z * (z.C * (R/s)^((3:ℝ)/2) * siteAverage S n R) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).mp up) hd.le
      _ ≤ factor z * (z.C * (R/s)^((3:ℝ)/2) * (factor z * S.A_a n R)) := by gcongr
      _ = _ := by ring

/-- Single pair of constants for the cell estimates. The same comparison
factor works for all radii at least the lattice spacing. -/
theorem toCell (z : ZhaoSiteInputs S) :
    Nonempty (ZhaoInputs S) := by
  have hd := zero_lt_one.trans_le (hfactor z)
  have hc := z.hc
  have hC := z.hC
  obtain ⟨C₀,hC₀,h₀,ht⟩ := torus_cells z (factor z) hd (fun n hn r hr => (comparable z hn hr).2.2)
  let C := max (z.C * factor z ^ 2) (max (8 * z.C * (factor z ^ 2)^2) C₀)
  have h1 : z.C * factor z ^ 2 ≤ C := le_max_left _ _
  have h2 : 8 * z.C * (factor z ^ 2)^2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : C₀ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨z.c / factor z ^ 2, C, by positivity, hC₀.trans_le h3, ?_, ?_, ?_, ?_, z.tree_upper_raw⟩⟩
  · intro n hn
    constructor
    · intro x
      obtain ⟨lo,up⟩ := pair_bounds z hn x
      exact ⟨lo,up.trans (mul_le_mul_of_nonneg_right h1
        (comparable z hn (le_max_right _ _)).1.le)⟩
    · intro r hr hr1
      obtain ⟨lo,up⟩ := small_bounds z hn hr hr1
      exact ⟨lo,up.trans (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr ((mesh_pos n).le.trans hr)))⟩
  · intro n hn s R hs hsR
    obtain ⟨hpos,lo,up⟩ := rough_bounds z hn hs hsR
    have hs0 := (mesh_pos n).trans_le hs
    have hR := hs0.trans_le hsR
    exact ⟨hpos,lo,up.trans (mul_le_mul_of_nonneg_right h1 (by positivity))⟩
  · intro n hn R hR
    exact (bubble_bound z hn hR).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (sq_nonneg _))
  · refine ⟨h₀, fun l hl => ?_⟩
    obtain ⟨n₀,hn₀⟩ := ht l hl
    refine ⟨max n₀ 1, fun n hn => ?_⟩
    obtain ⟨hnn, hu, hv⟩ := hn₀ n (le_trans (le_max_left _ _) hn)
    have ha : mesh n ≤ 1 := by unfold mesh; exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hL : 1 ≤ (evenSide l : ℝ) := by unfold evenSide; exact_mod_cast (by omega : 1 ≤ 2 * (l + 1))
    have haL := (comparable z (le_trans (le_max_right _ _) hn) (ha.trans hL)).1
    exact ⟨hnn,fun x hx => (hu x hx).trans (mul_le_mul_of_nonneg_right h3 haL.le),
      fun x hx hy => (hv x hx hy).trans (mul_le_mul_of_nonneg_right h3 haL.le)⟩

end Phi4Critical.Proofs.SiteAverage
end
