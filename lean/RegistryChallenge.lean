-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Critical continuum phi^4_3 model, external inputs, and main theorem definitions

All public definitions and external input structures for the compared results
(Theorem 1.1, Lemma 4.1, and Lemma 4.2 of version 2 of the paper) stand in this
single module so that `RegistryChallenge.lean` uses the exact same definition
order and terms.

All external results are explicit inputs. The real shift bound, the periodic
field limit, and the transport of conditional predictions are proved in Lean.
The continuation uses a fixed exterior collar and mass-specific sharp traces.
-/

@[expose] public section
noncomputable section

namespace Phi4Critical.Model

open Filter MeasureTheory Set
open scoped Topology BigOperators

/-! ## 1. Euclidean three-space, cubes, test functions, and tempered field laws -/

/-- Euclidean three-dimensional space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The coordinate supremum norm `|x|_∞ = max(|x₀|, |x₁|, |x₂|)` on `ℝ³`. -/
def supNorm (x : E3) : ℝ :=
  max |x 0| (max |x 1| |x 2|)

/-- The closed cube `Q_r = [-r, r]³ ⊂ ℝ³`. -/
def cube (r : ℝ) : Set E3 :=
  {x : E3 | supNorm x ≤ r}

/-- Real-valued Schwartz test functions `𝓢(ℝ³, ℝ)`. -/
abbrev RealTest : Type := SchwartzMap E3 ℝ

/-- Real tempered distributions `𝓢'(ℝ³, ℝ)` with the strong dual topology. -/
abbrev TemperedField : Type := StrongDual ℝ RealTest

instance : MeasurableSpace TemperedField := borel TemperedField
instance : BorelSpace TemperedField := ⟨rfl⟩

/-- Borel probability laws on tempered distributions. -/
abbrev FieldLaw : Type := ProbabilityMeasure TemperedField

/-- A profile is a nonnegative smooth compactly supported function of integral one. -/
def IsProfile (f : RealTest) : Prop :=
  HasCompactSupport (f : E3 → ℝ) ∧ (∀ x : E3, 0 ≤ f x) ∧ ∫ x : E3, f x = 1

/-- A nonzero nonnegative smooth compactly supported test function. -/
def IsNonzeroNonnegCompactTest (f : RealTest) : Prop :=
  HasCompactSupport (f : E3 → ℝ) ∧ (∀ x : E3, 0 ≤ f x) ∧ ∃ x : E3, 0 < f x

/-- Dilation `(D_r f)(x) = r⁻³ f(x / r)` on Schwartz test functions for `r > 0`. -/
def dilateTest (r : ℝ) (hr : 0 < r) : RealTest →L[ℝ] RealTest :=
  (r ^ (-3 : ℝ)) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')) : E3 ≃L[ℝ] E3)

/-- Continuous dual pullback `ω ↦ ω ∘ A` on `TemperedField`. -/
def dualPrecomp (A : RealTest →L[ℝ] RealTest) : TemperedField →L[ℝ] TemperedField :=
  ContinuousLinearMap.precomp ℝ A

/-- Rescaling map `ω ↦ s⁻¹ • (ω ∘ D_r)` on tempered distributions. -/
def scaleFieldMap (r : ℝ) (hr : 0 < r) (s : ℝ) : TemperedField →L[ℝ] TemperedField :=
  s⁻¹ • dualPrecomp (dilateTest r hr)

/-- Law of the rescaled field `X_r / s` on `TemperedField`. -/
def rescaledFieldLaw (μ : FieldLaw) (r : ℝ) (hr : 0 < r) (s : ℝ) : FieldLaw :=
  μ.map (scaleFieldMap r hr s)

/-- `ν` is an infrared accumulation law of `X_R / scale(R)` as `R → ∞`. -/
def IsAccumulationLaw (μ : FieldLaw) (scale : ℝ → ℝ) (ν : FieldLaw) : Prop :=
  ∃ (R : ℕ → ℝ) (hR : ∀ j : ℕ, 1 ≤ R j),
    Tendsto R atTop atTop ∧
    Tendsto
      (fun j => rescaledFieldLaw μ (R j) (lt_of_lt_of_le zero_lt_one (hR j)) (scale (R j)))
      atTop (𝓝 ν)

/-- Cube average `A(r) = r⁻³ ∫_{Q_r} G(x) dx`. -/
def cubeAverage (G : E3 → ℝ) (r : ℝ) : ℝ :=
  r ^ (-3 : ℝ) * ∫ x in cube r, G x

/-- Mean of a smeared field `Φ(f)` under law `μ`. -/
def fieldMean (μ : FieldLaw) (f : RealTest) : ℝ :=
  ∫ ω : TemperedField, ω f ∂μ.toMeasure

/-- Covariance `Cov_μ(Φ(f), Φ(h))`. -/
def fieldCov (μ : FieldLaw) (f h : RealTest) : ℝ :=
  ∫ ω : TemperedField, (ω f - fieldMean μ f) * (ω h - fieldMean μ h) ∂μ.toMeasure

/-- Variance `Var_μ(Φ(f))`. -/
def fieldVar (μ : FieldLaw) (f : RealTest) : ℝ :=
  fieldCov μ f f

/-- Centered fourth cumulant `cum_μ(Φ(f₁), Φ(f₂), Φ(f₃), Φ(f₄))`. -/
def fieldFourthCumulant (μ : FieldLaw) (f₁ f₂ f₃ f₄ : RealTest) : ℝ :=
  (∫ ω : TemperedField,
      (ω f₁ - fieldMean μ f₁) * (ω f₂ - fieldMean μ f₂) *
      (ω f₃ - fieldMean μ f₃) * (ω f₄ - fieldMean μ f₄) ∂μ.toMeasure) -
    fieldCov μ f₁ f₂ * fieldCov μ f₃ f₄ -
    fieldCov μ f₁ f₃ * fieldCov μ f₂ f₄ -
    fieldCov μ f₁ f₄ * fieldCov μ f₂ f₃

/-- A locally integrable function `G` represents the displacement covariance density of `μ`. -/
def RepresentsCovDensity (μ : FieldLaw) (G : E3 → ℝ) : Prop :=
  LocallyIntegrable G volume ∧
    ∀ f h : RealTest,
      fieldCov μ f h = ∫ x : E3, ∫ y : E3, f x * h y * G (x - y)

/-! ## 2. Euclidean isometries, plane reflections, and reflection positivity -/

/-- A Euclidean rigid motion `x ↦ Q x + v` on `ℝ³`. -/
structure EuclideanMotion where
  rot : E3 ≃ₗᵢ[ℝ] E3
  shift : E3

/-- Action of a Euclidean motion on points of `ℝ³`. -/
def EuclideanMotion.apply (T : EuclideanMotion) (x : E3) : E3 :=
  T.rot x + T.shift

/-- Inverse of a Euclidean motion: `T⁻¹(x) = Q⁻¹(x - v) = Q⁻¹ x - Q⁻¹ v`. -/
def EuclideanMotion.symm (T : EuclideanMotion) : EuclideanMotion where
  rot := T.rot.symm
  shift := -(T.rot.symm T.shift)

/-- Translation of a Schwartz test function: `(translateTest v f)(x) = f (x + v)`. -/
def translateTest (v : E3) : RealTest →L[ℝ] RealTest :=
  SchwartzMap.compCLMOfAntilipschitz ℝ (K := 1)
    ((Function.HasTemperateGrowth.id).add (Function.HasTemperateGrowth.const v))
    (isometry_add_right v).antilipschitzWith

/-- Pullback of a Schwartz test function along a Euclidean motion:
`(motionTest T f)(x) = f(T⁻¹(x)) = f(Q⁻¹(x - v))`. -/
def motionTest (T : EuclideanMotion) : RealTest →L[ℝ] RealTest :=
  (translateTest (-T.shift)).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ T.rot.symm.toContinuousLinearEquiv)

/-- Pushforward of a tempered distribution under a Euclidean motion:
`(motionFieldMap T ω)(f) = ω (motionTest T.symm f) = ω (f ∘ T)`, so `δ_p ↦ δ_{T(p)}`. -/
def motionFieldMap (T : EuclideanMotion) : TemperedField →L[ℝ] TemperedField :=
  dualPrecomp (motionTest T.symm)

/-- Pushforward of a field law under a Euclidean motion. -/
def pushforwardMotion (T : EuclideanMotion) (μ : FieldLaw) : FieldLaw :=
  μ.map (motionFieldMap T)

/-- Euclidean invariance of a field law under all rigid motions of `ℝ³`. -/
def IsEuclideanInvariant (μ : FieldLaw) : Prop :=
  ∀ T : EuclideanMotion, pushforwardMotion T μ = μ

/-- Linear reflection across the hyperplane orthogonal to `v` (defined via `Submodule.reflection`
on `(ℝ · v)ᗮ`, equal to `x ↦ x - 2 ⟨x, v⟩ v` when `‖v‖ = 1`). -/
def reflectLinear (v : E3) : E3 ≃ₗᵢ[ℝ] E3 :=
  (Submodule.span ℝ ({v} : Set E3))ᗮ.reflection

/-- Plane reflection across `{x : ⟨x - x₀, v⟩ = 0}` for unit normal `v`. -/
def planeReflection (x₀ v : E3) : EuclideanMotion where
  rot := reflectLinear v
  shift := (2 * inner ℝ x₀ v) • v

/-- Open positive half-space `{x : ⟨x - x₀, v⟩ > 0}` of the plane `(x₀, v)`. -/
def openHalfSpace (x₀ v : E3) : Set E3 :=
  {x : E3 | 0 < inner ℝ (x - x₀) v}

/-- A finite polynomial observable of smeared fields. -/
structure FieldPoly where
  terms : ℕ
  coeff : Fin terms → ℝ
  deg : Fin terms → ℕ
  tests : (k : Fin terms) → Fin (deg k) → RealTest

/-- Evaluation of a polynomial observable on a tempered distribution. -/
def FieldPoly.eval (P : FieldPoly) (ω : TemperedField) : ℝ :=
  ∑ k : Fin P.terms, P.coeff k * ∏ j : Fin (P.deg k), ω (P.tests k j)

/-- A polynomial observable is supported in a region `U` if every test function has compact
support contained in `U`. -/
def FieldPoly.SupportedIn (P : FieldPoly) (U : Set E3) : Prop :=
  ∀ (k : Fin P.terms) (j : Fin (P.deg k)),
    HasCompactSupport (P.tests k j : E3 → ℝ) ∧ tsupport (P.tests k j : E3 → ℝ) ⊆ U

/-- Transport of a polynomial observable under a Euclidean motion. -/
def FieldPoly.transform (T : EuclideanMotion) (P : FieldPoly) : FieldPoly where
  terms := P.terms
  coeff := P.coeff
  deg := P.deg
  tests := fun k j => motionTest T (P.tests k j)

/-- Reflection positivity of `μ` across every plane in `ℝ³` on compactly supported
polynomial tests in the open positive half-space. -/
def IsReflectionPositive (μ : FieldLaw) : Prop :=
  ∀ (x₀ v : E3), ‖v‖ = 1 → ∀ (P : FieldPoly),
    P.SupportedIn (openHalfSpace x₀ v) →
    0 ≤ ∫ ω : TemperedField,
      P.eval ω * (P.transform (planeReflection x₀ v)).eval ω ∂μ.toMeasure

/-! ## 3. Explicit periodic cubic lattice `ϕ⁴₃` model -/

/-- Dyadic lattice spacing `a = 2⁻ⁿ`. -/
def mesh (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℤ))

/-- Positive even integer torus side length `L = 2 (halfL + 1) ∈ 2ℕ_{>0}`. -/
def evenSide (halfL : ℕ) : ℕ := 2 * (halfL + 1)

/-- Number of lattice sites per axis on the periodic torus of side `2(halfL + 1)` and mesh `2⁻ⁿ`. -/
def sideCount (n halfL : ℕ) : ℕ := evenSide halfL * 2 ^ n

instance sideCount_neZero (n halfL : ℕ) : NeZero (sideCount n halfL) :=
  ⟨Nat.mul_ne_zero
    (Nat.mul_ne_zero (Nat.succ_ne_zero 1) (Nat.succ_ne_zero halfL))
    (pow_ne_zero n (Nat.succ_ne_zero 1))⟩

/-- Periodic cubic lattice `Λ_{a,L} = (ℤ / (L · 2ⁿ) ℤ)³` for positive even `L = 2(halfL + 1)`. -/
abbrev LatSite (n halfL : ℕ) : Type := Fin 3 → ZMod (sideCount n halfL)

/-- Shortest signed periodic integer representative in `[-N/2, N/2)` for `N > 0`. -/
def shortestCoord (N : ℕ) (k : ZMod N) : ℤ :=
  if 2 * k.val < N then (k.val : ℤ) else (k.val : ℤ) - (N : ℤ)

/-- Physical position of a lattice site in `[-L/2, L/2)³ ⊂ ℝ³`. -/
def sitePos (n halfL : ℕ) (x : LatSite n halfL) : E3 :=
  WithLp.toLp 2 (fun i : Fin 3 => mesh n * (shortestCoord (sideCount n halfL) (x i) : ℝ))

/-- Nearest-neighbor step in coordinate direction `j` on `Λ_{a,L}`. -/
def siteStep (n halfL : ℕ) (x : LatSite n halfL) (j : Fin 3) : LatSite n halfL :=
  fun i => if i = j then x i + 1 else x i

/-- Explicit periodic lattice `ϕ⁴₃` action with bare quadratic coefficient `b = 1 + μ + B_a`:
`E(φ) = (a/2) ∑_{x,j} (φ(x+e_j) - φ(x))² + a³ ∑_x (λ φ(x)⁴ + (b/2) φ(x)²)`. -/
def latticeAction (n halfL : ℕ) (lam b : ℝ) (φ : LatSite n halfL → ℝ) : ℝ :=
  (mesh n / 2) * ∑ x : LatSite n halfL, ∑ j : Fin 3, (φ (siteStep n halfL x j) - φ x) ^ 2 +
    (mesh n) ^ 3 * ∑ x : LatSite n halfL, (lam * (φ x) ^ 4 + (b / 2) * (φ x) ^ 2)

/-- Unnormalized Boltzmann weight `exp(-E(φ))` on `ℝ^{Λ_{a,L}}`. -/
def latticeWeight (n halfL : ℕ) (lam b : ℝ) (φ : LatSite n halfL → ℝ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-latticeAction n halfL lam b φ))

/-- Partition function `Z_{a,L,λ,b} = ∫ exp(-E(φ)) dφ`. -/
def latticePartition (n halfL : ℕ) (lam b : ℝ) : ENNReal :=
  ∫⁻ φ : LatSite n halfL → ℝ, latticeWeight n halfL lam b φ

/-- Explicit periodic lattice `ϕ⁴₃` Gibbs measure on `ℝ^{Λ_{a,L}}`. -/
def latticeGibbsMeasure (n halfL : ℕ) (lam b : ℝ) : Measure (LatSite n halfL → ℝ) :=
  (latticePartition n halfL lam b)⁻¹ • volume.withDensity (latticeWeight n halfL lam b)

/-- Smeared lattice observable `φ_a(f) = a³ ∑_x f(pos(x)) φ(x)`. -/
def latticeSmear (n halfL : ℕ) (f : RealTest) (φ : LatSite n halfL → ℝ) : ℝ :=
  (mesh n) ^ 3 * ∑ x : LatSite n halfL, f (sitePos n halfL x) * φ x

/-- Periodic lattice two-point function `S_{n,L,b}(x) = E[φ(0) φ(x)]`. -/
def latticeTwoPoint (n halfL : ℕ) (lam b : ℝ) (x : LatSite n halfL) : ℝ :=
  ∫ φ : LatSite n halfL → ℝ, φ 0 * φ x ∂(latticeGibbsMeasure n halfL lam b)

/-- Centered lattice square `Q_a(φ) = a³ ∑_x (φ(x)² - C_a(0))`. -/
def latticeCenteredSquare (n halfL : ℕ) (C_a0 : ℝ) (φ : LatSite n halfL → ℝ) : ℝ :=
  (mesh n) ^ 3 * ∑ x : LatSite n halfL, ((φ x) ^ 2 - C_a0)

/-- Piecewise-constant cell fill of an infinite-lattice kernel `F : ℤ³ → ℝ` at mesh `a`. -/
def cellFillInt (a : ℝ) (F : (Fin 3 → ℤ) → ℝ) (x : E3) : ℝ :=
  F (fun i => round (x i / a))

/-- Piecewise-constant cell fill of a periodic-torus kernel `S : Λ_{n,L} → ℝ` on `ℝ³`. -/
def cellFillTorus (n halfL : ℕ) (S : LatSite n halfL → ℝ) (x : E3) : ℝ :=
  S (fun i => (round (x i / mesh n) : ZMod (sideCount n halfL)))

/-- Lattice convolution `(S *_a h)(u) = a³ ∑_v S(u - v) h(v)` on `Λ_{n,L}`. -/
def latticeConv (n halfL : ℕ) (S h : LatSite n halfL → ℝ) (u : LatSite n halfL) : ℝ :=
  (mesh n) ^ 3 * ∑ v : LatSite n halfL, S (u - v) * h v

/-- Negative half fourth cumulant on `Λ_{n,L}` for four lattice weights `h₁, ..., h₄`. -/
def latticeNegHalfCum4 (n halfL : ℕ) (lam b : ℝ)
    (h₁ h₂ h₃ h₄ : LatSite n halfL → ℝ) : ℝ :=
  let μ := latticeGibbsMeasure n halfL lam b
  let Z (h : LatSite n halfL → ℝ) (φ : LatSite n halfL → ℝ) : ℝ :=
    (mesh n) ^ 3 * ∑ x : LatSite n halfL, h x * φ x
  let C2 (u v : LatSite n halfL → ℝ) : ℝ := ∫ φ, Z u φ * Z v φ ∂μ
  let M4 : ℝ := ∫ φ, Z h₁ φ * Z h₂ φ * Z h₃ φ * Z h₄ φ ∂μ
  (-1 / 2 : ℝ) * (M4 - C2 h₁ h₂ * C2 h₃ h₄ - C2 h₁ h₃ * C2 h₂ h₄ - C2 h₁ h₄ * C2 h₂ h₃)

/-- Half-side index for dyadic torus side `2^(k+1) = 2 * (2^k)`. -/
def dyadicHalf (k : ℕ) : ℕ := 2 ^ k - 1

/-! The deterministic Sobolev coordinates of [G, §1.1, Proposition 3.2].
Take V = H³ on the torus, with H⁻³ its Polish dual. Periodizing a Schwartz test
gives a continuous linear map into V. Its dual gives a periodic distribution on
Euclidean space. No zero extension across a face is used. -/
structure TorusFrame (k : ℕ) where
  V : Type
  [group : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [polish : PolishSpace (StrongDual ℝ V)]
  point : E3 → StrongDual ℝ V
  periodize : RealTest →L[ℝ] V
  /-- On these tests only the central copy can contribute at a lattice site. -/
  central : ∀ (n : ℕ) (x : LatSite n (dyadicHalf k)) (f : RealTest),
    tsupport (f : E3 → ℝ) ⊆ cube ((evenSide (dyadicHalf k) : ℝ) / 4) →
      point (sitePos n (dyadicHalf k) x) (periodize f) = f (sitePos n (dyadicHalf k) x)

attribute [instance] TorusFrame.group TorusFrame.space TorusFrame.polish

namespace TorusFrame

variable {k : ℕ} (H : TorusFrame k)

/-- H⁻³ on the torus, with the Borel sigma-field. -/
abbrev State := StrongDual ℝ H.V

instance : MeasurableSpace H.State := borel H.State
instance : BorelSpace H.State := ⟨rfl⟩

/-- Continuous periodic extension by transposition. -/
def periodic : H.State →L[ℝ] TemperedField := ContinuousLinearMap.precomp ℝ H.periodize

/-- The atomic field on the full torus in [G], before passage to the limit. -/
def atomic (n : ℕ) (φ : LatSite n (dyadicHalf k) → ℝ) : H.State :=
  ∑ x, ((mesh n) ^ 3 * φ x) • H.point (sitePos n (dyadicHalf k) x)

/-- The periodic field used jointly with the full centered square. -/
def latticeField (n : ℕ) (φ : LatSite n (dyadicHalf k) → ℝ) : TemperedField :=
  H.periodic (H.atomic n φ)

end TorusFrame

/-! ## 4. Setup and external cited preprint hypotheses -/

/-- The `ϕ⁴₃` continuum and lattice objects of Section 1 and Section 2 (coupling `λ > 0`,
counterterms `B_a, C_a(0)`, infinite-lattice critical bare mass `b_c(a)` and free-lattice
two-point function `G_a`, critical renormalized mass `μ_c`, continuum torus laws `T_{L,m}`
for dyadic side `L = 2^(k+1)`). -/
structure Phi4Data where
  lam : ℝ
  hlam : 0 < lam
  B_a : ℕ → ℝ
  C_a0 : ℕ → ℝ
  b_c : ℕ → ℝ
  G_a : ℕ → (Fin 3 → ℤ) → ℝ
  mu_c : ℝ
  torusLaw : ℕ → ℝ → FieldLaw

/-- Agreement with the local weak limit in [G, §7], tested only against finite
lists of smooth compactly supported functions. -/
def IsCriticalLaw (S : Phi4Data) (ν : FieldLaw) : Prop :=
  ∀ (d : ℕ) (f : Fin d → RealTest), (∀ i, HasCompactSupport (f i : E3 → ℝ)) →
    ∀ Φ : BoundedContinuousFunction (Fin d → ℝ) ℝ,
      Tendsto (fun k => ∫ ω, Φ (fun i => ω (f i)) ∂(S.torusLaw k S.mu_c).toMeasure)
        atTop (𝓝 (∫ ω, Φ (fun i => ω (f i)) ∂ν.toMeasure))

/-- Agreement of all finite compact smooth observations. -/
def SameLocalLaw (P Q : FieldLaw) : Prop :=
  ∀ (d : ℕ) (f : Fin d → RealTest), (∀ i, HasCompactSupport (f i : E3 → ℝ)) →
    ∀ Φ : BoundedContinuousFunction (Fin d → ℝ) ℝ,
      (∫ ω, Φ (fun i => ω (f i)) ∂P.toMeasure) =
        ∫ ω, Φ (fun i => ω (f i)) ∂Q.toMeasure

/-- The real logarithm of the centered mass-tilt denominator Dₐ(t) in the proof of
[G, Proposition 3.2], with base mass b on the torus of side 2^(k+1). -/
def latticeLogTilt (S : Phi4Data) (k n : ℕ) (b t : ℝ) : ℝ :=
  Real.log (∫ φ, Real.exp (((b - t) / 2) * latticeCenteredSquare n (dyadicHalf k) (S.C_a0 n) φ)
    ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (1 + b + S.B_a n)))

/-- Critical lattice renormalization parameter `d_a = b_c(a) - 1 - B_a`. -/
def Phi4Data.d_a (S : Phi4Data) (n : ℕ) : ℝ :=
  S.b_c n - 1 - S.B_a n

/-- Cell-filled infinite-lattice two-point function at mesh `a = 2⁻ⁿ`. -/
def Phi4Data.G_a_cell (S : Phi4Data) (n : ℕ) : E3 → ℝ :=
  cellFillInt (mesh n) (S.G_a n)

/-- Lattice cube average `A_a(r) = r⁻³ ∫_{Q_r} G_a`. -/
def Phi4Data.A_a (S : Phi4Data) (n : ℕ) (r : ℝ) : ℝ :=
  cubeAverage (S.G_a_cell n) r

/-- Periodic torus two-point function at critical bare mass `b_c(a)`. -/
def Phi4Data.S_lat (S : Phi4Data) (n halfL : ℕ) : LatSite n halfL → ℝ :=
  latticeTwoPoint n halfL S.lam (S.b_c n)

/-- Cell-filled periodic torus two-point function at `b_c(a)`. -/
def Phi4Data.S_cell (S : Phi4Data) (n halfL : ℕ) : E3 → ℝ :=
  cellFillTorus n halfL (S.S_lat n halfL)

/-- The displacement index and its physical position for the infinite cubic lattice. -/
def roundedIndex (n : ℕ) (x : E3) : Fin 3 → ℤ := fun i => round (x i / mesh n)

def gridPoint (n : ℕ) (z : Fin 3 → ℤ) : E3 :=
  WithLp.toLp 2 (fun i => mesh n * (z i : ℝ))

/-- Lattice integral with counting weight a³ over the closed cube, as in [Z]. -/
def siteSum (n : ℕ) (r : ℝ) (F : (Fin 3 → ℤ) → ℝ) : ℝ :=
  (mesh n)^3 * ∑' z, if supNorm (gridPoint n z) ≤ r then F z else 0

def siteAverage (S : Phi4Data) (n : ℕ) (r : ℝ) : ℝ :=
  r⁻¹ ^ 3 * siteSum n r (S.G_a n)

/-- The preimage of the closed lattice cube under nearest-site rounding. -/
def siteWindow (n : ℕ) (r : ℝ) : Set E3 :=
  {x | supNorm (gridPoint n (roundedIndex n x)) ≤ r}

/-- Discrete estimates from Zhao [Z] at mesh a = 2⁻ⁿ, n ≥ 1. The infinite-volume pair is
evaluated on lattice sites. The finite pair uses shortest periodic coordinates. -/
structure ZhaoSiteInputs (S : Phi4Data) where
  c : ℝ
  C : ℝ
  hc : 0 < c
  hC : 0 < C
  /-- [Z, Proposition 2, (3.3)]. -/
  pair : ∀ n, 1 ≤ n → ∀ z,
    let t := max (supNorm (gridPoint n z)) (mesh n)
    c * siteAverage S n t ≤ S.G_a n z ∧ S.G_a n z ≤ C * siteAverage S n t
  small : ∀ n, 1 ≤ n → ∀ r, mesh n ≤ r → r ≤ 1 →
    c * r⁻¹ ≤ siteAverage S n r ∧ siteAverage S n r ≤ C * r⁻¹
  rough : ∀ n, 1 ≤ n → ∀ s R, mesh n ≤ s → s ≤ R →
    0 < siteAverage S n R ∧
    c * (R / s) ≤ siteAverage S n s / siteAverage S n R ∧
    siteAverage S n s / siteAverage S n R ≤ C * (R / s) ^ ((3 : ℝ) / 2)
  /-- [Z, Proposition 2, (3.4)]. -/
  bubble : ∀ n, 1 ≤ n → ∀ R, 1 ≤ R →
    siteSum n R (fun z => (S.G_a n z)^2) + (12*S.lam)⁻¹ ≤ C * R^3 * siteAverage S n R ^ 2
  /-- [Z, (3.12) and following paragraph], at sites of a sufficiently large
  even torus and for all sufficiently fine meshes depending on its size. -/
  torus : ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h →
    let L := (evenSide h : ℝ)
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      (∀ u, 0 ≤ S.S_lat n h u) ∧
      (∀ z : Fin 3 → ℤ, supNorm (gridPoint n z) ≤ L/10 →
        |S.S_lat n h (fun i => (z i : ZMod (sideCount n h))) - S.G_a n z| ≤ C * siteAverage S n L) ∧
      (∀ z : Fin 3 → ℤ, supNorm (gridPoint n z) ≤ L/2 → L/10 < supNorm (gridPoint n z) →
        S.S_lat n h (fun i => (z i : ZMod (sideCount n h))) ≤ C * siteAverage S n L)
  /-- [Z, (B.2)] for nonnegative weights at critical bare mass. -/
  tree_upper_raw : ∀ (n halfL : ℕ), 1 ≤ n →
    ∀ h₁ h₂ h₃ h₄ : LatSite n halfL → ℝ,
      (∀ x, 0 ≤ h₁ x) → (∀ x, 0 ≤ h₂ x) → (∀ x, 0 ≤ h₃ x) → (∀ x, 0 ≤ h₄ x) →
      let μ := latticeGibbsMeasure n halfL S.lam (S.b_c n)
      let F (h : LatSite n halfL → ℝ) := latticeConv n halfL (S.S_lat n halfL) h
      let Z (h : LatSite n halfL → ℝ) (φ : LatSite n halfL → ℝ) :=
        (mesh n) ^ 3 * ∑ y : LatSite n halfL, h y * φ y
      let halfCovSq (x : LatSite n halfL) :=
        (1 / 2 : ℝ) * ((∫ φ, (φ x) ^ 2 * Z h₃ φ * Z h₄ φ ∂μ) -
          (∫ φ, (φ x) ^ 2 ∂μ) * (∫ φ, Z h₃ φ * Z h₄ φ ∂μ))
      latticeNegHalfCum4 n halfL S.lam (S.b_c n) h₁ h₂ h₃ h₄ ≤
        12 * S.lam * (mesh n) ^ 3 * ∑ x : LatSite n halfL, F h₁ x * F h₂ x * halfCovSq x

/-- Cited estimates of Goel 261-K ([K], Zenodo 25627788, Proposition 6.1): finite-torus
four-row inequality `(6.1)` with diagonal contact term `(12λ)⁻¹` and paired upper bounds. -/
structure Goel261KInputs (S : Phi4Data) where
  /-- Proposition 6.1, (6.1). Four-row inequality with two pairings `(12|34)` and `(13|24)`. -/
  four_row : ∀ (n halfL : ℕ), 1 ≤ n → ∀ (b : ℝ),
    ∀ (w h₁ h₂ h₃ h₄ : LatSite n halfL → ℝ),
      (∀ x, 0 ≤ w x) → (∀ x, 0 ≤ h₁ x) → (∀ x, 0 ≤ h₂ x) →
      (∀ x, 0 ≤ h₃ x) → (∀ x, 0 ≤ h₄ x) →
      let Slat := latticeTwoPoint n halfL S.lam b
      let F (h : LatSite n halfL → ℝ) := latticeConv n halfL Slat h
      let H (f g : LatSite n halfL → ℝ) (u v : LatSite n halfL) :=
        F f u * F g v + F f v * F g u
      let term (f₁ f₂ f₃ f₄ : LatSite n halfL → ℝ) :=
        (mesh n) ^ 6 * ∑ u : LatSite n halfL, ∑ v : LatSite n halfL,
          w u * w v * (Slat (u - v)) ^ 2 * H f₁ f₂ u v * H f₃ f₄ u v +
        (12 * S.lam)⁻¹ * (mesh n) ^ 3 * ∑ u : LatSite n halfL,
          (w u) ^ 2 * H f₁ f₂ u u * H f₃ f₄ u u
      ((mesh n) ^ 3 * ∑ u : LatSite n halfL, w u * F h₁ u * F h₂ u * F h₃ u * F h₄ u) ^ 2 ≤
        latticeNegHalfCum4 n halfL S.lam b h₁ h₂ h₃ h₄ *
          (term h₁ h₂ h₃ h₄ + term h₁ h₃ h₂ h₄)
  /-- Proposition 6.1 paired upper bounds: `0 ≤ D ≤ C₂(1,2)C₂(3,4)` and all three pairings. -/
  paired_upper : ∀ (n halfL : ℕ), 1 ≤ n → ∀ (b : ℝ),
    ∀ h₁ h₂ h₃ h₄ : LatSite n halfL → ℝ,
      (∀ x, 0 ≤ h₁ x) → (∀ x, 0 ≤ h₂ x) → (∀ x, 0 ≤ h₃ x) → (∀ x, 0 ≤ h₄ x) →
      let μ := latticeGibbsMeasure n halfL S.lam b
      let Z (h : LatSite n halfL → ℝ) (φ : LatSite n halfL → ℝ) :=
        (mesh n) ^ 3 * ∑ x : LatSite n halfL, h x * φ x
      let C2 (u v : LatSite n halfL → ℝ) := ∫ φ, Z u φ * Z v φ ∂μ
      let D := latticeNegHalfCum4 n halfL S.lam b h₁ h₂ h₃ h₄
      0 ≤ D ∧
      D ≤ C2 h₁ h₂ * C2 h₃ h₄ ∧
      D ≤ C2 h₁ h₃ * C2 h₂ h₄ ∧
      D ≤ C2 h₁ h₄ * C2 h₂ h₃

/-- Cited Gaussian/Wick even-moment domination from Ising block approximation ([K, §6.1])
and Huang ([H], Hexagon 2612.02399v2, (2.9)) transferred to the quartic lattice Gibbs law. -/
structure HuangInputs (S : Phi4Data) where
  /-- The order-j moment of a nonnegative smear of the Ising blocks with
  block size N at the prescribed lattice parameters. -/
  blockMoment : ∀ n halfL, ℝ → (LatSite n halfL → ℝ) → ℕ → ℕ → ℝ
  /-- [K, §6.1]. All fixed moments of the block approximation converge. -/
  block_limit : ∀ (n halfL : ℕ), 1 ≤ n → ∀ (b : ℝ) (h : LatSite n halfL → ℝ),
    (∀ x, 0 ≤ h x) → ∀ j : ℕ,
      Tendsto (blockMoment n halfL b h j) atTop
        (𝓝 (∫ φ, ((mesh n) ^ 3 * ∑ x, h x * φ x) ^ j ∂(latticeGibbsMeasure n halfL S.lam b)))
  /-- [H, (2.9)]. Eventual Wick domination of the block moments, using
  eventual ferromagnetism from [K, §6.1]. -/
  wick_block : ∀ (n halfL : ℕ), 1 ≤ n → ∀ (b : ℝ) (p : ℕ) (h : LatSite n halfL → ℝ),
    (∀ x, 0 ≤ h x) → ∀ᶠ N in atTop,
      blockMoment n halfL b h (2*p) N ≤
        (Nat.doubleFactorial (2*p - 1) : ℝ) * (blockMoment n halfL b h 2 N)^p

/-- The countable-coordinate realization of the trace in [G, Lemma 3.3]. -/
abbrev BoundaryTrace := ℕ → ℝ

/-- Results of Goel 287 on torus laws, boundary traces at fixed mass,
conditional equations and uniqueness. The mesh theorem is on the original
Sobolev torus. Each trace version is used only at its own mass. -/
structure Goel287Inputs (S : Phi4Data) where
  k_min : ℕ
  /-- The Sobolev model and the continuum law on each reference torus. -/
  frame : ∀ k, TorusFrame k
  rawLaw : ∀ k, ℝ → ProbabilityMeasure (frame k).State
  /-- The working law is the periodic image. All local charts used with this
  law have a buffer inside the central fundamental domain. -/
  periodic_law : ∀ k m, S.torusLaw k m = (rawLaw k m).map (frame k).periodic
  /-- [G, Proposition 3.2], weak convergence on the original torus Sobolev space. -/
  prop_3_2_torus : ∀ k, k_min ≤ k → ∀ m : ℝ,
    ∀ Φ : BoundedContinuousFunction (frame k).State ℝ,
      Tendsto
        (fun n =>
          ∫ φ, Φ ((frame k).atomic n φ)
            ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (1 + m + S.B_a n)))
        atTop (𝓝 (∫ z, Φ z ∂(rawLaw k m).toMeasure))
  /-- [G, §7, proof of Theorem 7.1]. The local limits of expectations exist.
  This statement supplies no measure on tempered distributions. -/
  volume_converges : ∀ (d : ℕ) (f : Fin d → RealTest),
    (∀ i, HasCompactSupport (f i : E3 → ℝ)) →
    ∀ Φ : BoundedContinuousFunction (Fin d → ℝ) ℝ, ∃ a : ℝ,
      Tendsto (fun k => ∫ ω, Φ (fun i => ω (f i)) ∂(S.torusLaw k S.mu_c).toMeasure)
        atTop (𝓝 a)
  /-- `[G, §7]`: `d_a → μ_c` and `L²` density convergence `ρ_{n,k} → 1` at each dyadic torus with k ≥ k_min. -/
  d_a_tendsto_mu_c : Tendsto S.d_a atTop (𝓝 S.mu_c)
  l2_density_convergence : ∀ (k : ℕ), k_min ≤ k →
    Tendsto
      (fun n =>
        let hL := dyadicHalf k
        let μ := latticeGibbsMeasure n hL S.lam (1 + S.mu_c + S.B_a n)
        let Z_d := (latticePartition n hL S.lam (S.b_c n)).toReal
        let Z_c := (latticePartition n hL S.lam (1 + S.mu_c + S.B_a n)).toReal
        let ρ (φ : LatSite n hL → ℝ) :=
          (Z_c / Z_d) * Real.exp
            (-((S.d_a n - S.mu_c) / 2) * (mesh n) ^ 3 * ∑ x, (φ x) ^ 2)
        ∫ φ, (ρ φ - 1) ^ 2 ∂μ)
      atTop (𝓝 0)
  /-- Lower threshold for the choice of high base mass. -/
  b_high : ℝ
  /-- [G, proof of Proposition 3.2]. The real logarithmic derivative of Dₐ is
  uniformly bounded on compact mass intervals. -/
  prop_3_2_log_deriv : ∀ (b : ℝ), b_high ≤ b → ∀ (k : ℕ), k_min ≤ k →
    ∀ K : Set ℝ, IsCompact K → ∃ M : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ t ∈ K, ‖deriv (latticeLogTilt S k n b) t‖ ≤ M
  /-- `[G, §1.1]`: bounded open charts in `ℝ³`, rigid chart transport, enclosing dyadic torus
  scale, and chart-measurable field events. -/
  Chart : Type
  chartTransport : EuclideanMotion → Chart → Chart
  chartEnclosing : Chart → ℕ
  hchartEnclosing : ∀ U, k_min ≤ chartEnclosing U
  chartSigma : Chart → MeasurableSpace TemperedField
  chartEvent_measurable : ∀ U E, @MeasurableSet _ (chartSigma U) E → MeasurableSet E
  chartEvent_transport : ∀ U T E, @MeasurableSet _ (chartSigma U) E →
    @MeasurableSet _ (chartSigma (chartTransport T U)) (motionFieldMap T.symm ⁻¹' E)
  /-- `[G, §7]`: `criticalLaw` is locally normal in the sense of `[G, §1.1]`: on every bounded
  chart `U`, every chart event of zero measure under the enclosing torus law has zero measure
  under `criticalLaw`. -/
  critical_locallyNormal : ∀ P, IsCriticalLaw S P → ∀ (U : Chart) (E : Set TemperedField),
    @MeasurableSet _ (chartSigma U) E →
    (S.torusLaw (chartEnclosing U) S.mu_c).toMeasure E = 0 →
    P.toMeasure E = 0
  /-- `[G, Theorem 1.1, Lemma 3.3, Proposition 5.1, §7]`:
  Bounded `C²` domains, countable boundary trace coordinates,
  one-sided collar-smear approximations (`Lemma 3.3`), interior tests, exterior events,
  common conditional kernels `κ_{D,m}`, and critical DLR uniqueness (`Theorem 7.1`). -/
  Domain : Type
  domTransport : EuclideanMotion → Domain → Domain
  domTransport_symm : ∀ D T, domTransport T.symm (domTransport T D) = D
  /-- A fixed bounded open outer collar of D, for example all exterior points
  at distance less than one from the boundary. Rigid motions preserve distance. -/
  domChart : Domain → Chart
  domChart_transport : ∀ D T, chartTransport T (domChart D) = domChart (domTransport T D)
  domEnclosing : Domain → EuclideanMotion → ℕ
  hdomEnclosing : ∀ D T, k_min ≤ domEnclosing D T
  hdomChart_le : ∀ D T, chartEnclosing (domChart D) ≤ domEnclosing D T
  domEnclosing_symm : ∀ D T, domEnclosing (domTransport T D) T.symm = domEnclosing D T
  /-- [G, Lemma 3.3, proof]. At each fixed mass the sharp trace has a Borel
  version read from the outer collar by a subsequence of smoothings. -/
  traceAt : Domain → ℝ → TemperedField → BoundaryTrace
  traceAt_chart : ∀ D m, @Measurable TemperedField BoundaryTrace (chartSigma (domChart D))
    inferInstance (traceAt D m)
  /-- `[G, §1.2]`: bounded measurable interior observables on `D` and exterior events on `D^{ext}`. -/
  IsInteriorTest : Domain → (TemperedField → ℝ) → Prop
  interiorTest_bounded : ∀ D F, IsInteriorTest D F → ∃ M : ℝ, ∀ ω, |F ω| ≤ M
  interiorTest_measurable : ∀ D F, IsInteriorTest D F → Measurable F
  interiorTest_transport : ∀ D T F, IsInteriorTest D F →
    IsInteriorTest (domTransport T D) (fun ω => F (motionFieldMap T.symm ω))
  IsExteriorEvent : Domain → Set TemperedField → Prop
  exteriorEvent_measurable : ∀ D E, IsExteriorEvent D E → MeasurableSet E
  collar_exterior : ∀ D E, @MeasurableSet _ (chartSigma (domChart D)) E → IsExteriorEvent D E
  exteriorEvent_transport : ∀ D T E, IsExteriorEvent D E →
    IsExteriorEvent (domTransport T D) (motionFieldMap T.symm ⁻¹' E)
  condKernel : Domain → ℝ → BoundaryTrace → (TemperedField → ℝ) → ℝ
  condKernel_measurable : ∀ D m F, IsInteriorTest D F →
    Measurable (fun s => condKernel D m s F)
  condKernel_bounded : ∀ D m F, IsInteriorTest D F → ∃ M : ℝ, ∀ s, |condKernel D m s F| ≤ M
  /-- [G, Proposition 5.1], tested on events in the bounded exterior collar.
  The enclosing torus contains D and this collar with a positive buffer. -/
  torus_cond_at : ∀ (D : Domain) (T : EuclideanMotion) (m : ℝ) (F : TemperedField → ℝ),
    IsInteriorTest D F → ∀ E, @MeasurableSet _ (chartSigma (domChart D)) E →
      ∫ ω in E, F ω ∂(S.torusLaw (domEnclosing D T) m).toMeasure =
        ∫ ω in E, condKernel D m (traceAt D m ω) F
          ∂(S.torusLaw (domEnclosing D T) m).toMeasure
  /-- `[G, §7]`: `criticalLaw` satisfies the exterior DLR conditional equation with `κ_{D,μ_c}`. -/
  critical_cond_eq : ∀ P, IsCriticalLaw S P → ∀ (D : Domain) (F : TemperedField → ℝ),
    IsInteriorTest D F →
    ∀ (E : Set TemperedField), IsExteriorEvent D E →
      ∫ ω in E, F ω ∂P.toMeasure =
        ∫ ω in E, condKernel D S.mu_c (traceAt D S.mu_c ω) F ∂P.toMeasure
  /-- `[G, Theorem 7.1]`: uniqueness of the locally normal DLR Gibbs state at `μ_c`. Any law
  `ν` that is locally normal on every bounded chart and satisfies the exterior DLR conditional
  equations agrees locally with the critical torus limit. Equality on the strong
  Schwartz dual is proved separately. -/
  uniqueness_gibbs_critical : ∀ (ν : FieldLaw),
    (∀ (U : Chart) (E : Set TemperedField), @MeasurableSet _ (chartSigma U) E →
      (S.torusLaw (chartEnclosing U) S.mu_c).toMeasure E = 0 → ν.toMeasure E = 0) →
    (∀ (D : Domain) (F : TemperedField → ℝ), IsInteriorTest D F →
      ∀ (E : Set TemperedField), IsExteriorEvent D E →
        ∫ ω in E, F ω ∂ν.toMeasure =
          ∫ ω in E, condKernel D S.mu_c (traceAt D S.mu_c ω) F ∂ν.toMeasure) →
    IsCriticalLaw S ν

/-- A local event belongs to the chart sigma-field. -/
abbrev Goel287Inputs.IsChartEvent {S : Phi4Data} (g : Goel287Inputs S) (U : g.Chart) :=
  @MeasurableSet TemperedField (g.chartSigma U)

/-- The explicit common lattice law on a sequence of growing dyadic tori. -/
def Phi4Data.diagonalLaw (S : Phi4Data) (n : ℕ) (m : ℝ) : Measure (LatSite n (dyadicHalf n) → ℝ) :=
  latticeGibbsMeasure n (dyadicHalf n) S.lam (1 + m + S.B_a n)

/-- Cited results of Peroni--Weber ([PW], arXiv:2612.37339v2, Theorems 1.1 & 1.10(i),
Lemma 1.6, (1.19)) together with `[G, Prop 5.1 & (5.1)]` for the high-mass infinite-volume law. -/
structure PeroniWeberInputs (S : Phi4Data) (hG : Goel287Inputs S) where
  m_PW : ℝ
  hm_PW : hG.b_high ≤ m_PW
  /-- Infinite-volume law constructed in `[G, Prop 5.1]` and Peroni--Weber law of `[PW]`. -/
  infVolLaw : ℝ → FieldLaw
  pwLaw : ℝ → FieldLaw
  /-- `[PW, Theorems 1.1 & 1.10(i)]`: Euclidean invariance of `pwLaw m` on `(m_PW, m_PW + 3)`. -/
  pw_euclidean_invariant : ∀ m : ℝ, m_PW < m → m < m_PW + 3 → IsEuclideanInvariant (pwLaw m)
  /-- The [PW] extension tested against f. At each mesh it reads the same
  periodic Gibbs configuration as the atomic smear. The extension operator
  itself is a parameter. We use the path a = 2⁻ⁿ, L = 2^(n+1). -/
  extension : ∀ n, RealTest → (LatSite n (dyadicHalf n) → ℝ) → ℝ
  extension_measurable : ∀ n f, Measurable (extension n f)
  /-- [G, Proposition 5.1 and §7] on the high-mass interval. The characteristic
  expectations of the atomic smears converge to those of the local limit. -/
  atomic_limit : ∀ m : ℝ, m_PW < m → m < m_PW + 3 →
    ∀ f : RealTest, HasCompactSupport (f : E3 → ℝ) →
      Tendsto (fun n => ∫ φ, Complex.exp ((latticeSmear n (dyadicHalf n) f φ : ℂ) * Complex.I)
        ∂(S.diagonalLaw n m))
        atTop (𝓝 (∫ ω, Complex.exp ((ω f : ℂ) * Complex.I) ∂(infVolLaw m).toMeasure))
  /-- [PW, proof of Theorem 1.1]. The characteristic expectations of the
  extended smears converge to those of the high-mass extension limit. -/
  extension_limit : ∀ m : ℝ, m_PW < m → m < m_PW + 3 →
    ∀ f : RealTest, HasCompactSupport (f : E3 → ℝ) →
      Tendsto (fun n => ∫ φ, Complex.exp ((extension n f φ : ℂ) * Complex.I)
        ∂(S.diagonalLaw n m))
        atTop (𝓝 (∫ ω, Complex.exp ((ω f : ℂ) * Complex.I) ∂(pwLaw m).toMeasure))
  /-- [PW, Lemma 1.6, (1.19), proof of Theorem 1.1, first paragraph].
  The expected absolute difference of the two characters decays with the mesh. -/
  character_error : ∀ m : ℝ, m_PW < m → m < m_PW + 3 →
    ∀ f : RealTest, HasCompactSupport (f : E3 → ℝ) →
      ∃ C α : ℝ, 0 < α ∧ ∀ᶠ n in atTop,
        ∫ φ, ‖Complex.exp ((latticeSmear n (dyadicHalf n) f φ : ℂ) * Complex.I) -
            Complex.exp ((extension n f φ : ℂ) * Complex.I)‖
          ∂(S.diagonalLaw n m) ≤ C * mesh n ^ α
  /-- `[G, Prop 5.1]`: `infVolLaw m` satisfies the exterior DLR conditional equation on `D`. -/
  infVolLaw_cond_at : ∀ (m : ℝ), m_PW < m →
    ∀ (D : hG.Domain) (F : TemperedField → ℝ), hG.IsInteriorTest D F →
      ∀ (E : Set TemperedField), hG.IsExteriorEvent D E →
        ∫ ω in E, F ω ∂(infVolLaw m).toMeasure =
          ∫ ω in E, hG.condKernel D m (hG.traceAt D m ω) F ∂(infVolLaw m).toMeasure
  /-- `[G, (5.1)]`: same-mass mutual local equivalence of `infVolLaw m` and every enclosing
  torus law `T_{L,m}` (`k ≥ chartEnclosing U`) on bounded charts `U` for `m > m_PW` (cross-mass
  equivalence is derived in Lean via exponential tilt). -/
  infVolLaw_chart_equiv_torus : ∀ (m : ℝ), m_PW < m →
    ∀ (U : hG.Chart) (k : ℕ), hG.chartEnclosing U ≤ k →
      ∀ (E : Set TemperedField), hG.IsChartEvent U E →
        ((infVolLaw m).toMeasure E = 0 ↔ (S.torusLaw k m).toMeasure E = 0)

/-- Model-independent standard analytical inputs absent from Mathlib:
(1) Minlos–Lévy tightness and subsequential compactness from uniform continuity
    in probability at zero on the nuclear Schwartz space,
(2) Prokhorov sequential compactness on `𝓢'(ℝ³) × ℝ` from weakly convergent first
    marginals and uniformly bounded first absolute moment in the real coordinate.
The joint exponential-tilt identification, transport of collar observations, local normality
transfer, and analytic continuation of conditional kernels are all proved in Lean. -/
structure StandardAnalysisInputs where
  /-- Minlos–Lévy on the nuclear Schwartz space, stated using uniform
  continuity in probability at zero. The bounded gauge min(|x|,1) controls
  |exp(ix)-1|/2 and gives the usual equicontinuity criterion. -/
  minlos_levy : ∀ {ι : Type*} (μ : ι → FieldLaw) (q : RealTest → ℝ),
    ContinuousAt q 0 → q 0 = 0 →
    (∀ i f, ∫ ω, min |ω f| (1 : ℝ) ∂(μ i).toMeasure ≤ q f) →
    IsTightMeasureSet (Set.range (fun i => (μ i : Measure TemperedField))) ∧
    ∀ (seq : ℕ → ι), ∃ (φ : ℕ → ℕ) (ν : FieldLaw),
      StrictMono φ ∧ Tendsto (fun j => μ (seq (φ j))) atTop (𝓝 ν)
  /-- Prokhorov sequential compactness on `TemperedField × ℝ`: if a sequence of Borel
  probability measures `ν_n` on `TemperedField × ℝ` has weakly convergent `TemperedField`-marginals
  (to a tight law `μ₀`) and uniformly bounded first absolute moment in the `ℝ`-coordinate, then
  some subsequence converges weakly against all bounded continuous functions to a Borel probability
  measure `J` on `TemperedField × ℝ`. -/
  prokhorov_product : ∀ (ν : ℕ → ProbabilityMeasure (TemperedField × ℝ)) (μ₀ : FieldLaw),
    IsTightMeasureSet {(μ₀.toMeasure : Measure TemperedField)} →
    (∀ Φ : BoundedContinuousFunction TemperedField ℝ,
      Tendsto (fun n => ∫ p, Φ p.1 ∂(ν n).toMeasure) atTop (𝓝 (∫ ω, Φ ω ∂μ₀.toMeasure))) →
    (∃ C : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Integrable (fun p : TemperedField × ℝ => |p.2|) (ν n).toMeasure ∧
      ∫ p, |p.2| ∂(ν n).toMeasure ≤ C) →
    ∃ (φ : ℕ → ℕ) (J : ProbabilityMeasure (TemperedField × ℝ)),
      StrictMono φ ∧
      ∀ Ψ : BoundedContinuousFunction (TemperedField × ℝ) ℝ,
        Tendsto (fun j => ∫ p, Ψ p ∂(ν (φ j)).toMeasure) atTop (𝓝 (∫ p, Ψ p ∂J.toMeasure))

/-! ## 5. Main theorem and core lemma conclusion predicates -/

/-- Covariance identity on the smooth compact tests of the paper. -/
def CompactCovariance (P : FieldLaw) (G : E3 → ℝ) : Prop :=
  LocallyIntegrable G volume ∧ ∀ f g : RealTest,
    HasCompactSupport (f : E3 → ℝ) → HasCompactSupport (g : E3 → ℝ) →
    fieldCov P f g = ∫ x : E3, ∫ y : E3, f x * g y * G (x - y)

/-- A radial version exists and no such version is Coulomb on an initial interval. -/
def RadialExclusion (P : FieldLaw) : Prop :=
  (∃ k : ℝ → ℝ, CompactCovariance P (fun x => k ‖x‖)) ∧
  ∀ k : ℝ → ℝ, CompactCovariance P (fun x => k ‖x‖) →
    ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) b), k t = a / t

/-- Finiteness of fourth moments on compact smooth tests. -/
def FiniteFourth (P : FieldLaw) : Prop :=
  ∀ f : RealTest, HasCompactSupport (f : E3 → ℝ) →
    MemLp (fun ω : TemperedField => ω f) 4 P.toMeasure

/-- Finiteness of every integral occurring in reflection positivity. -/
def FiniteReflection (μ : FieldLaw) : Prop :=
  ∀ (x₀ v : E3), ‖v‖ = 1 → ∀ (P : FieldPoly),
    P.SupportedIn (openHalfSpace x₀ v) →
    Integrable (fun ω => P.eval ω * (P.transform (planeReflection x₀ v)).eval ω) μ.toMeasure

/-- Full conclusion of Theorem 1.1 (`\label{main}`), including the abstract's pointwise
a.e. decay corollary at large distances (`1 ≤ ‖x‖`) and the shape-uniform lower bound `(3.2)`. -/
def Theorem1Conclusion (P : FieldLaw) (fStar : RealTest) : Prop :=
  ∃ G : E3 → ℝ,
    let A := cubeAverage G
    let V (r : ℝ) (hr : 0 < r) := fieldVar P (dilateTest r hr fStar)
    RepresentsCovDensity P G ∧
    (∀ (r : ℝ) (hr : 0 < r),
      0 < A r ∧ 0 < V r hr ∧
      MemLp (fun ω : TemperedField => ω (dilateTest r hr fStar)) 2 P.toMeasure) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᵐ x : E3 ∂volume, c * A ‖x‖ ≤ G x ∧ G x ≤ C * A ‖x‖) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (r : ℝ) (hr : 0 < r), c * A r ≤ V r hr ∧ V r hr ≤ C * A r) ∧
    (∃ eps xi c C c_pt C_pt : ℝ,
      0 < eps ∧ 0 < xi ∧ 0 < c ∧ 0 < C ∧ 0 < c_pt ∧ 0 < C_pt ∧
      (∀ (s R : ℝ), 1 ≤ s → s ≤ R →
        c * (R / s) ^ (1 + eps) ≤ A s / A R ∧
        A s / A R ≤ C * (R / s) ^ ((3 : ℝ) / 2 - xi)) ∧
      (∀ᵐ x : E3 ∂volume, 1 ≤ ‖x‖ →
        c_pt * ‖x‖ ^ (-((3 : ℝ) / 2 - xi)) ≤ G x ∧
        G x ≤ C_pt * ‖x‖ ^ (-(1 + eps)))) ∧
    -- Shape-uniform lower bound (3.2): constant depends only on common support bound Q_K
    (∀ K : ℝ, 0 < K → ∃ c_K : ℝ, 0 < c_K ∧
      ∀ f₁ f₂ f₃ f₄ : RealTest,
        IsProfile f₁ → IsProfile f₂ → IsProfile f₃ → IsProfile f₄ →
        tsupport (f₁ : E3 → ℝ) ⊆ cube K → tsupport (f₂ : E3 → ℝ) ⊆ cube K →
        tsupport (f₃ : E3 → ℝ) ⊆ cube K → tsupport (f₄ : E3 → ℝ) ⊆ cube K →
        ∀ (r : ℝ) (hr : 0 < r),
          c_K * (A r) ^ 2 * min r 1 ≤
            (-1 / 2 : ℝ) * fieldFourthCumulant P
              (dilateTest r hr f₁) (dilateTest r hr f₂)
              (dilateTest r hr f₃) (dilateTest r hr f₄)) ∧
    -- Two-sided fourth cumulant scaling (1.2)
    (∀ f₁ f₂ f₃ f₄ : RealTest,
      IsProfile f₁ → IsProfile f₂ → IsProfile f₃ → IsProfile f₄ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (r : ℝ) (hr : 0 < r),
          let D := -(fieldFourthCumulant P
            (dilateTest r hr f₁) (dilateTest r hr f₂)
            (dilateTest r hr f₃) (dilateTest r hr f₄))
          c * (V r hr) ^ 2 * min r 1 ≤ D ∧ D ≤ C * (V r hr) ^ 2 * min r 1) ∧
    IsTightMeasureSet
      {m : Measure TemperedField |
        ∃ (r : ℝ) (hr : 1 ≤ r),
          m = (rescaledFieldLaw P r
                (lt_of_lt_of_le zero_lt_one hr)
                (Real.sqrt (V r (lt_of_lt_of_le zero_lt_one hr))) : Measure TemperedField)} ∧
    (∃ ν : FieldLaw, IsAccumulationLaw P
      (fun r => if hr : 0 < r then Real.sqrt (V r hr) else 1) ν) ∧
    (∀ ν : FieldLaw,
      IsAccumulationLaw P
        (fun r => if hr : 0 < r then Real.sqrt (V r hr) else 1) ν →
      ∀ g₁ g₂ g₃ g₄ : RealTest,
        IsNonzeroNonnegCompactTest g₁ → IsNonzeroNonnegCompactTest g₂ →
        IsNonzeroNonnegCompactTest g₃ → IsNonzeroNonnegCompactTest g₄ →
        fieldFourthCumulant ν g₁ g₂ g₃ g₄ < 0)

/-- Full conclusion of Lemma 4.1 (`\label{covariance}`): Euclidean invariance and reflection
positivity across every plane for `criticalLaw` and for every accumulation law of
`X_R / √A(R)` as `R → ∞`. -/
def Lemma2Conclusion (P : FieldLaw) : Prop :=
  IsEuclideanInvariant P ∧
  IsReflectionPositive P ∧
  ∀ (G : E3 → ℝ), RepresentsCovDensity P G →
    ∀ (ν : FieldLaw),
      IsAccumulationLaw P (fun r => Real.sqrt (cubeAverage G r)) ν →
      IsEuclideanInvariant ν ∧ IsReflectionPositive ν

/-- Full conclusion of Lemma 4.2 (exclusion of a local Coulomb limit): no accumulation law
of `X_R / √A(R)` as `R → ∞` has a radial displacement covariance density `k(|x|)` with
`k(t) = a₀ / t` a.e. on `(0, b₀)` for `a₀, b₀ > 0`. -/
def Lemma3Conclusion (P : FieldLaw) : Prop :=
  ∀ (G : E3 → ℝ), RepresentsCovDensity P G →
    ∀ (ν : FieldLaw),
      IsAccumulationLaw P (fun r => Real.sqrt (cubeAverage G r)) ν →
      ∀ (k : ℝ → ℝ), RepresentsCovDensity ν (fun x => k ‖x‖) →
        ¬ ∃ (a₀ b₀ : ℝ), 0 < a₀ ∧ 0 < b₀ ∧
          ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) b₀)), k t = a₀ / t

/-- **Theorem 1.1** (Section 1, `\label{main}`): For fixed positive coupling `λ > 0`,
a fixed reference profile `f_*` (smooth, nonnegative, compactly supported and of integral one),
the cited inputs of Zhao, Goel 261-K, Huang,
Goel 287 and Peroni–Weber, and the two standard analytical inputs, there is a
unique centered tempered field law `Φ` realizing the critical compact-test limits.
(1) `Φ` has a locally integrable displacement covariance density `G` with `0 < A(r), V_r < ∞`,
    `G(x) ≍ A(|x|)` a.e., and `V_r ≍ A(r)` for all `r > 0`;
(2) Strict two-sided infrared powers `(1.1)`: `c (R/s)^{1+ε} ≤ A(s)/A(R) ≤ C (R/s)^{3/2 - ξ}`
    for `1 ≤ s ≤ R` (and hence pointwise a.e. decay `c' |x|^{-(3/2-ξ)} ≤ G(x) ≤ C' |x|^{-(1+ε)}`
    for `|x| ≥ 1`);
(3) For each K > 0 the lower bound (3.2) on minus half the fourth cumulant
    holds uniformly for four profiles supported in Q_K at every r > 0.
    For any four profiles, including repetitions and overlaps, (1.2) bounds
    minus the fourth cumulant above and below by profile-dependent positive
    multiples of V_r² min(r,1) for every r > 0.
(4) Tightness of the laws of `X_r / √V_r` (`r ≥ 1`) on tempered distributions, existence
    of an accumulation law, finite fourth moments on compact tests, and strictly
    negative fourth cumulant on every quadruple of nonzero nonnegative smooth compactly
    supported tests for every accumulation law as `r → ∞`. Each such limit admits
    a radial density on compact tests and excludes a Coulomb interval. -/
theorem theorem_1_1
    (S : Phi4Data)
    (hSite : ZhaoSiteInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs.{0})
    (fStar : RealTest) (hfStar : IsProfile fStar) :
    ∃ P : FieldLaw, IsCriticalLaw S P ∧ (∀ Q, IsCriticalLaw S Q → Q = P) ∧
      (∀ f : RealTest, fieldMean P f = 0) ∧ FiniteFourth P ∧
      (∀ ν, IsAccumulationLaw P
        (fun r => if hr : 0 < r then Real.sqrt (fieldVar P (dilateTest r hr fStar)) else 1) ν →
        FiniteFourth ν ∧ RadialExclusion ν) ∧ Theorem1Conclusion P fStar := by
  sorry

/-- **Lemma 4.1** (Section 4, `\label{covariance}`): Under the cited inputs of `[Z]`, `[K]`,
`[H]`, `[G]`, `[PW]` and `StandardAnalysisInputs`, the unique tempered realization
of the critical zero-field continuum law is Euclidean invariant and reflection positive
across every plane (for real polynomials in smeared fields with compactly supported tests in
the open half-space, with integrable reflection products), and the same holds for every accumulation law of `X_R / √A(R)` as
`R → ∞`. -/
theorem lemma_4_1
    (S : Phi4Data)
    (hSite : ZhaoSiteInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs.{0}) :
    ∃ P : FieldLaw, IsCriticalLaw S P ∧ (∀ Q, IsCriticalLaw S Q → Q = P) ∧
      FiniteReflection P ∧
      (∀ G, RepresentsCovDensity P G → ∀ ν,
        IsAccumulationLaw P (fun r => Real.sqrt (cubeAverage G r)) ν → FiniteReflection ν) ∧
      Lemma2Conclusion P := by
  sorry

/-- **Lemma 4.2** (Section 4): Under the cited inputs of `[Z]`, `[K]`, `[H]`, `[G]`, `[PW]`,
and `StandardAnalysisInputs`, the critical law has a unique tempered realization.
Every accumulation law at cube-average normalization admits a radial density.
For any radial displacement covariance density `k` of any accumulation law of `X_R / √A(R)` as
`R → ∞`, there are no `a₀, b₀ > 0` with `k(t) = a₀ / t` almost everywhere on `(0, b₀)`. -/
theorem lemma_4_2
    (S : Phi4Data)
    (hSite : ZhaoSiteInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs.{0}) :
    ∃ P : FieldLaw, IsCriticalLaw S P ∧ (∀ Q, IsCriticalLaw S Q → Q = P) ∧
      (∀ G, CompactCovariance P G → ∀ ν,
        IsAccumulationLaw P (fun r => Real.sqrt (cubeAverage G r)) ν → RadialExclusion ν) ∧
      Lemma3Conclusion P := by
  sorry

end Phi4Critical.Model
end
