-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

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
(Theorem 1.1, Lemma 4.1, and Lemma 4.2 of version 1 of the paper) stand in this
single module so that `RegistryChallenge.lean` uses the exact same definition
order and terms.

External cited preprints ([Z] Zhao, [K] Goel 261-K, [H] Huang, [G] Goel 287,
[PW] Peroni--Weber) and two model-independent standard nuclear-space compactness
theorems absent from Mathlib (Minlos--Levy tightness and Prokhorov product
compactness) are stated as explicit named hypotheses. Three fields of
`Goel287Inputs` go beyond `[G]` verbatim as modeling strengthenings:
(i) `torus_mesh_weak_limit` assumes weak mesh convergence and tightness of the
zero-extended torus laws on `TemperedField = 𝓢'(ℝ³)` for all real masses (stronger
than `[G, Proposition 3.2]` in `H⁻³(𝕋_L³)`);
(ii) `traceMap` fixes a single mass-independent Borel trace map across all real
masses (a step derived in Section 4 of the paper from cross-mass equivalence); and
(iii) `collarApprox_transport` and `collarApprox_tendsto_ae` assume a globally
`E(3)`-equivariant a.e.-convergent collar approximation family (packaging and
strengthening Section 4's transported-approximation step beyond `[G, Lemma 3.3]`).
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

/-- Atomic tempered distribution associated to a lattice configuration `φ`. -/
def latticeToField (n halfL : ℕ) (φ : LatSite n halfL → ℝ) : TemperedField :=
  ∑ x : LatSite n halfL,
    ((mesh n) ^ 3 * φ x) •
      (BoundedContinuousFunction.evalCLM ℝ (sitePos n halfL x)).comp
        (SchwartzMap.toBoundedContinuousFunctionCLM ℝ E3 ℝ)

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

/-! ## 4. Setup and external cited preprint hypotheses -/

/-- The `ϕ⁴₃` continuum and lattice objects of Section 1 and Section 2 (coupling `λ > 0`,
counterterms `B_a, C_a(0)`, infinite-lattice critical bare mass `b_c(a)` and free-lattice
two-point function `G_a`, critical renormalized mass `μ_c`, continuum torus laws `T_{L,m}`
for dyadic side `L = 2^(k+1)`, and the critical zero-field continuum law `Φ`). -/
structure Phi4Setup where
  lam : ℝ
  hlam : 0 < lam
  B_a : ℕ → ℝ
  C_a0 : ℕ → ℝ
  b_c : ℕ → ℝ
  G_a : ℕ → (Fin 3 → ℤ) → ℝ
  mu_c : ℝ
  torusLaw : ℕ → ℝ → FieldLaw
  criticalLaw : FieldLaw

/-- Critical lattice renormalization parameter `d_a = b_c(a) - 1 - B_a`. -/
def Phi4Setup.d_a (S : Phi4Setup) (n : ℕ) : ℝ :=
  S.b_c n - 1 - S.B_a n

/-- Cell-filled infinite-lattice two-point function at mesh `a = 2⁻ⁿ`. -/
def Phi4Setup.G_a_cell (S : Phi4Setup) (n : ℕ) : E3 → ℝ :=
  cellFillInt (mesh n) (S.G_a n)

/-- Lattice cube average `A_a(r) = r⁻³ ∫_{Q_r} G_a`. -/
def Phi4Setup.A_a (S : Phi4Setup) (n : ℕ) (r : ℝ) : ℝ :=
  cubeAverage (S.G_a_cell n) r

/-- Periodic torus two-point function at critical bare mass `b_c(a)`. -/
def Phi4Setup.S_lat (S : Phi4Setup) (n halfL : ℕ) : LatSite n halfL → ℝ :=
  latticeTwoPoint n halfL S.lam (S.b_c n)

/-- Cell-filled periodic torus two-point function at `b_c(a)`. -/
def Phi4Setup.S_cell (S : Phi4Setup) (n halfL : ℕ) : E3 → ℝ :=
  cellFillTorus n halfL (S.S_lat n halfL)

/-- Cited estimates of Zhao ([Z], Zenodo 25449305): Proposition 2 (`comp`, `rough`, `bubble`),
periodic torus comparison `(3.12)` and following paragraph, and raw squared-site tree bound
`(B.2)` (the reduction to `F₁ F₂ F₃ F₄` is proved in Lean from `paired_upper`). -/
structure ZhaoInputs (S : Phi4Setup) where
  c_Z : ℝ
  C_Z : ℝ
  hc_Z : 0 < c_Z
  hC_Z : 0 < C_Z
  /-- Zhao Proposition 2, (3): `G_a(x) ≍ A_a(|x|_∞ ∨ a)` and `A_a(r) ≍ r⁻¹` for `a ≤ r ≤ 1`. -/
  comp : ∀ (n : ℕ), 1 ≤ n →
    (∀ x : E3,
      c_Z * S.A_a n (max (supNorm x) (mesh n)) ≤ S.G_a_cell n x ∧
      S.G_a_cell n x ≤ C_Z * S.A_a n (max (supNorm x) (mesh n))) ∧
    (∀ r : ℝ, mesh n ≤ r → r ≤ 1 →
      c_Z * r⁻¹ ≤ S.A_a n r ∧ S.A_a n r ≤ C_Z * r⁻¹)
  /-- Zhao Proposition 2, (4): `c_Z (R/s) ≤ A_a(s)/A_a(R) ≤ C_Z (R/s)^{3/2}` for `a ≤ s ≤ R`. -/
  rough : ∀ (n : ℕ), 1 ≤ n → ∀ (s R : ℝ), mesh n ≤ s → s ≤ R →
    0 < S.A_a n R ∧
    c_Z * (R / s) ≤ S.A_a n s / S.A_a n R ∧
    S.A_a n s / S.A_a n R ≤ C_Z * (R / s) ^ ((3 : ℝ) / 2)
  /-- Zhao Proposition 2, (5): `∫_{Q_R} G_a² + (12λ)⁻¹ ≤ C_Z R³ A_a(R)²` for `R ≥ 1`. -/
  bubble : ∀ (n : ℕ), 1 ≤ n → ∀ (R : ℝ), 1 ≤ R →
    (∫ x in cube R, (S.G_a_cell n x) ^ 2) + (12 * S.lam)⁻¹ ≤
      C_Z * R ^ 3 * (S.A_a n R) ^ 2
  /-- Zhao (3.12) & following paragraph: periodic torus comparison for large even `L = 2(halfL+1)`
  and sufficiently fine mesh `n ≥ n₀(halfL)`. -/
  torus_comp : ∃ halfL₀ : ℕ, ∀ (halfL : ℕ), halfL₀ ≤ halfL →
    let L : ℝ := (evenSide halfL : ℝ)
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      (∀ x : LatSite n halfL, 0 ≤ S.S_lat n halfL x) ∧
      (∀ x : E3, supNorm x ≤ L / 10 →
        |S.S_cell n halfL x - S.G_a_cell n x| ≤ C_Z * S.A_a n L) ∧
      (∀ x : E3, supNorm x < L / 2 → L / 10 < supNorm x →
        S.S_cell n halfL x ≤ C_Z * S.A_a n L)
  /-- Zhao (B.2) in raw squared-site form:
  `D ≤ 12λ · a³ ∑_x F₁(x) F₂(x) · (1/2) Cov(φ(x)², Z₃ Z₄)`. -/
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
four-row inequality `(6)` with diagonal contact term `(12λ)⁻¹` and paired upper bounds. -/
structure Goel261KInputs (S : Phi4Setup) where
  /-- Proposition 6.1, (6): four-row inequality with two pairings `(12|34)` and `(13|24)`. -/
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
structure HuangInputs (S : Phi4Setup) where
  wick_even : ∀ (n halfL : ℕ), 1 ≤ n → ∀ (b : ℝ),
    ∀ (p : ℕ) (h : LatSite n halfL → ℝ), (∀ x, 0 ≤ h x) →
      let μ := latticeGibbsMeasure n halfL S.lam b
      let Z (φ : LatSite n halfL → ℝ) := (mesh n) ^ 3 * ∑ x : LatSite n halfL, h x * φ x
      ∫ φ, (Z φ) ^ (2 * p) ∂μ ≤
        ((Nat.doubleFactorial (2 * p - 1) : ℝ)) * (∫ φ, (Z φ) ^ 2 ∂μ) ^ p

/-- Cited results of Goel 287 ([G], Zenodo 25645977) together with three explicit modeling
strengthenings used in Section 4: finite-marginal and weak mesh/volume limits (with
`torus_mesh_weak_limit` strengthening `[G, Prop 3.2]` from `H⁻³(𝕋_L³)` to weak convergence
and tightness of zero-extended laws on `TemperedField = 𝓢'(ℝ³)` for all real masses),
`d_a → μ_c` and `L²` density convergence (§7, Theorem 7.1), Proposition 3.2 log-partition mass-shift
bound, bounded charts and local normality (§1.1, §7), sharp boundary traces (with a single
mass-independent `traceMap` across all real masses, derived in Section 4 from cross-mass
equivalence, and a globally `E(3)`-equivariant a.e.-convergent collar approximation family
`collarApprox_transport`/`collarApprox_tendsto_ae` packaging Section 4's transported-approximation
step beyond `[G, Lemma 3.3]`), exterior DLR conditional equations with common conditional kernels
(Theorem 1.1, Proposition 5.1), and uniqueness of the locally normal DLR state at `μ_c` (Theorem 7.1). -/
structure Goel287Inputs (S : Phi4Setup) where
  k_min : ℕ
  /-- `[G, §7]`: weak mesh convergence on finite-dimensional marginals of compactly supported
  smooth tests inside the torus to `torusLaw k m` for dyadic side `L = 2^(k+1)`. -/
  mesh_limit_torus : ∀ (k : ℕ), k_min ≤ k → ∀ (m : ℝ),
    ∀ (d : ℕ) (f : Fin d → RealTest),
      (∀ i, HasCompactSupport (f i : E3 → ℝ) ∧
        tsupport (f i : E3 → ℝ) ⊆ cube ((evenSide (dyadicHalf k) : ℝ) / 4)) →
      ∀ Φ : BoundedContinuousFunction (Fin d → ℝ) ℝ,
        Tendsto
          (fun n =>
            ∫ φ, Φ (fun i => latticeSmear n (dyadicHalf k) (f i) φ)
              ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (1 + m + S.B_a n)))
          atTop (𝓝 (∫ ω, Φ (fun i => ω (f i)) ∂(S.torusLaw k m).toMeasure))
  /-- Modeling strengthening of `[G, Prop 3.2 & §7]`: weak mesh convergence of the zero-extended
  periodic lattice field laws to `torusLaw k m` on all of `TemperedField = 𝓢'(ℝ³)` for each
  dyadic side `L = 2^(k+1)` (`k ≥ k_min`) and each real mass parameter `m`, with `torusLaw k m`
  tight on `TemperedField` (stronger than `[G, Prop 3.2]` in `H⁻³(𝕋_L³)`). -/
  torus_mesh_weak_limit : ∀ (k : ℕ), k_min ≤ k → ∀ (m : ℝ),
    IsTightMeasureSet {((S.torusLaw k m).toMeasure : Measure TemperedField)} ∧
    ∀ Φ : BoundedContinuousFunction TemperedField ℝ,
      Tendsto
        (fun n =>
          ∫ φ, Φ (latticeToField n (dyadicHalf k) φ)
            ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (1 + m + S.B_a n)))
        atTop (𝓝 (∫ ω, Φ ω ∂(S.torusLaw k m).toMeasure))
  /-- `[G, §7]`: weak volume convergence on finite-dimensional marginals of compactly supported
  smooth tests `torusLaw k mu_c → criticalLaw` as `k → ∞`. -/
  volume_limit_critical : ∀ (d : ℕ) (f : Fin d → RealTest),
    (∀ i, HasCompactSupport (f i : E3 → ℝ)) →
    ∀ Φ : BoundedContinuousFunction (Fin d → ℝ) ℝ,
      Tendsto
        (fun k => ∫ ω, Φ (fun i => ω (f i)) ∂(S.torusLaw k S.mu_c).toMeasure)
        atTop (𝓝 (∫ ω, Φ (fun i => ω (f i)) ∂S.criticalLaw.toMeasure))
  /-- `[G, §7]`: `d_a → μ_c` and `L²` density convergence `ρ_{n,k} → 1` at each dyadic torus. -/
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
  /-- `[G, Prop 3.2]` uniform one-shift exponential estimate (`E_b[exp((δ/2) Q_a)] ≤ C`
  uniformly in `n` for each real shift `δ`; derived in §4 from the log-derivative estimate
  of `[G, Prop 3.2]`). The two-shift `E_b[exp(A |Q_a|)]` bound is proved in Lean from `±2A`. -/
  b_high : ℝ
  prop_3_2_mass_shift : ∀ (b : ℝ), b_high ≤ b → ∀ (k : ℕ), k_min ≤ k → ∀ (δ : ℝ),
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∫ φ, Real.exp ((δ / 2) * latticeCenteredSquare n (dyadicHalf k) (S.C_a0 n) φ)
        ∂(latticeGibbsMeasure n (dyadicHalf k) S.lam (1 + b + S.B_a n)) ≤ C
  /-- `[G, §1.1]`: bounded open charts in `ℝ³`, rigid chart transport, enclosing dyadic torus
  scale, and chart-measurable field events. -/
  Chart : Type
  chartTransport : EuclideanMotion → Chart → Chart
  chartEnclosing : Chart → ℕ
  hchartEnclosing : ∀ U, k_min ≤ chartEnclosing U
  IsChartEvent : Chart → Set TemperedField → Prop
  chartEvent_measurable : ∀ U E, IsChartEvent U E → MeasurableSet E
  chartEvent_transport : ∀ U T E, IsChartEvent U E →
    IsChartEvent (chartTransport T U) (motionFieldMap T.symm ⁻¹' E)
  /-- `[G, §7]`: `criticalLaw` is locally normal in the sense of `[G, §1.1]`: on every bounded
  chart `U`, every chart event of zero measure under the enclosing torus law has zero measure
  under `criticalLaw`. -/
  critical_locallyNormal : ∀ (U : Chart) (E : Set TemperedField),
    IsChartEvent U E →
    (S.torusLaw (chartEnclosing U) S.mu_c).toMeasure E = 0 →
    S.criticalLaw.toMeasure E = 0
  /-- `[G, Theorem 1.1, Lemma 3.3, Proposition 5.1, §7]`:
  Bounded `C²` domains, boundary trace spaces (Hausdorff topological measurable spaces),
  one-sided collar-smear approximations (`Lemma 3.3`), interior tests, exterior events,
  common conditional kernels `κ_{D,m}`, and critical DLR uniqueness (`Theorem 7.1`). -/
  Domain : Type
  domTransport : EuclideanMotion → Domain → Domain
  domTransport_symm : ∀ D T, domTransport T.symm (domTransport T D) = D
  domChart : Domain → Chart
  domEnclosing : Domain → EuclideanMotion → ℕ
  hdomEnclosing : ∀ D T, k_min ≤ domEnclosing D T
  hdomChart_le : ∀ D T, chartEnclosing (domChart D) ≤ domEnclosing D T
  hdomChart_transport_le : ∀ D T,
    chartEnclosing (chartTransport T.symm (domChart (domTransport T D))) ≤ domEnclosing D T
  domEnclosing_symm : ∀ D T, domEnclosing (domTransport T D) T.symm = domEnclosing D T
  TraceSpace : Domain → Type
  traceMeas : ∀ D, MeasurableSpace (TraceSpace D)
  traceTop : ∀ D, TopologicalSpace (TraceSpace D)
  traceT2 : ∀ D, @T2Space (TraceSpace D) (traceTop D)
  /-- Modeling strengthening packaging Section 4's cross-mass equivalence step: a single
  mass-independent Borel boundary trace map `traceMap D` shared across all real masses
  (whereas `[G, Lemma 3.3]` constructs a trace version at one fixed mass). -/
  traceMap : ∀ D, TemperedField → TraceSpace D
  traceMap_measurable : ∀ D,
    @Measurable TemperedField (TraceSpace D) inferInstance (traceMeas D) (traceMap D)
  traceTransport : ∀ D (T : EuclideanMotion), TraceSpace D → TraceSpace (domTransport T D)
  traceTransport_measurable : ∀ D T,
    @Measurable (TraceSpace D) (TraceSpace (domTransport T D))
      (traceMeas D) (traceMeas (domTransport T D)) (traceTransport D T)
  traceTransport_continuous : ∀ D T,
    @Continuous (TraceSpace D) (TraceSpace (domTransport T D))
      (traceTop D) (traceTop (domTransport T D)) (traceTransport D T)
  traceTransport_symm : ∀ D T (s : TraceSpace D),
    Eq.rec (motive := fun D' _ => TraceSpace D')
      (traceTransport (domTransport T D) T.symm (traceTransport D T s))
      (domTransport_symm D T) = s
  /-- `[G, Lemma 3.3]`: boundary trace events lie in the collar chart `domChart D`. -/
  domChart_traceEvent : ∀ D (E : Set (TraceSpace D)),
    @MeasurableSet (TraceSpace D) (traceMeas D) E → IsChartEvent (domChart D) (traceMap D ⁻¹' E)
  /-- Modeling strengthening of `[G, Lemma 3.3]` packaging Section 4's transported-approximation
  step: a globally `E(3)`-equivariant family of collar approximations (`collarApprox_transport`)
  converging a.e. under every enclosing reference torus law at `b_high` (`collarApprox_tendsto_ae`,
  with the non-convergence event in `domChart D`). -/
  collarApprox : ∀ D, ℕ → TemperedField → TraceSpace D
  collarApprox_transport : ∀ D (T : EuclideanMotion) (n : ℕ) (ω : TemperedField),
    collarApprox (domTransport T D) n (motionFieldMap T ω) =
      traceTransport D T (collarApprox D n ω)
  collarConvEvent_isChart : ∀ D,
    IsChartEvent (domChart D)
      {ω : TemperedField |
        ¬ Tendsto (fun n => collarApprox D n ω) atTop (@nhds _ (traceTop D) (traceMap D ω))}
  collarApprox_tendsto_ae : ∀ (D : Domain) (k : ℕ), chartEnclosing (domChart D) ≤ k →
    ∀ᵐ ω ∂(S.torusLaw k b_high).toMeasure,
      Tendsto (fun n => collarApprox D n ω) atTop (@nhds _ (traceTop D) (traceMap D ω))
  /-- `[G, §1.2]`: bounded measurable interior observables on `D` and exterior events on `D^{ext}`. -/
  IsInteriorTest : Domain → (TemperedField → ℝ) → Prop
  interiorTest_bounded : ∀ D F, IsInteriorTest D F → ∃ M : ℝ, ∀ ω, |F ω| ≤ M
  interiorTest_measurable : ∀ D F, IsInteriorTest D F → Measurable F
  interiorTest_transport : ∀ D T F, IsInteriorTest D F →
    IsInteriorTest (domTransport T D) (fun ω => F (motionFieldMap T.symm ω))
  IsExteriorEvent : Domain → Set TemperedField → Prop
  exteriorEvent_measurable : ∀ D E, IsExteriorEvent D E → MeasurableSet E
  exteriorEvent_of_trace : ∀ D (E : Set (TraceSpace D)),
    @MeasurableSet (TraceSpace D) (traceMeas D) E → IsExteriorEvent D (traceMap D ⁻¹' E)
  exteriorEvent_transport : ∀ D T E, IsExteriorEvent D E →
    IsExteriorEvent (domTransport T D) (motionFieldMap T.symm ⁻¹' E)
  condKernel : ∀ D, ℝ → TraceSpace D → (TemperedField → ℝ) → ℝ
  condKernel_measurable : ∀ D m F, IsInteriorTest D F →
    @Measurable (TraceSpace D) ℝ (traceMeas D) inferInstance (fun s => condKernel D m s F)
  condKernel_bounded : ∀ D m F, IsInteriorTest D F → ∃ M : ℝ, ∀ s, |condKernel D m s F| ≤ M
  /-- `[G, Theorem 1.1 & Proposition 5.1]`: `T_{L,m}` satisfies the exterior DLR conditional
  equation with kernel `κ_{D,m}`. -/
  torus_cond_eq : ∀ (D : Domain) (T : EuclideanMotion) (m : ℝ) (F : TemperedField → ℝ),
    IsInteriorTest D F →
    ∀ (E : Set TemperedField), IsExteriorEvent D E →
      ∫ ω in E, F ω ∂(S.torusLaw (domEnclosing D T) m).toMeasure =
        ∫ ω in E, condKernel D m (traceMap D ω) F
          ∂(S.torusLaw (domEnclosing D T) m).toMeasure
  /-- `[G, §7]`: `criticalLaw` satisfies the exterior DLR conditional equation with `κ_{D,μ_c}`. -/
  critical_cond_eq : ∀ (D : Domain) (F : TemperedField → ℝ),
    IsInteriorTest D F →
    ∀ (E : Set TemperedField), IsExteriorEvent D E →
      ∫ ω in E, F ω ∂S.criticalLaw.toMeasure =
        ∫ ω in E, condKernel D S.mu_c (traceMap D ω) F ∂S.criticalLaw.toMeasure
  /-- `[G, Theorem 7.1]`: uniqueness of the locally normal DLR Gibbs state at `μ_c`. Any law
  `ν` that is locally normal on every bounded chart and satisfies the exterior DLR conditional
  equations for all domains `D`, interior tests `F`, and exterior events `E` equals `criticalLaw`. -/
  uniqueness_gibbs_critical : ∀ (ν : FieldLaw),
    (∀ (U : Chart) (E : Set TemperedField), IsChartEvent U E →
      (S.torusLaw (chartEnclosing U) S.mu_c).toMeasure E = 0 → ν.toMeasure E = 0) →
    (∀ (D : Domain) (F : TemperedField → ℝ), IsInteriorTest D F →
      ∀ (E : Set TemperedField), IsExteriorEvent D E →
        ∫ ω in E, F ω ∂ν.toMeasure =
          ∫ ω in E, condKernel D S.mu_c (traceMap D ω) F ∂ν.toMeasure) →
    ν = S.criticalLaw

/-- Cited results of Peroni--Weber ([PW], arXiv:2612.37339v2, Theorems 1.1 & 1.10(i),
Lemma 1.6, (1.19)) together with `[G, Prop 5.1 & (5.1)]` for the high-mass infinite-volume law. -/
structure PeroniWeberInputs (S : Phi4Setup) (hG : Goel287Inputs S) where
  m_PW : ℝ
  hm_PW : hG.b_high ≤ m_PW
  /-- Infinite-volume law constructed in `[G, Prop 5.1]` and Peroni--Weber law of `[PW]`. -/
  infVolLaw : ℝ → FieldLaw
  pwLaw : ℝ → FieldLaw
  /-- `[PW, Theorems 1.1 & 1.10(i)]`: Euclidean invariance of `pwLaw m` on `(m_PW, ∞)`. -/
  pw_euclidean_invariant : ∀ m : ℝ, m_PW < m → IsEuclideanInvariant (pwLaw m)
  /-- `[PW, Lemma 1.6, (1.19), start of Thm 1.1 proof]`: `pwLaw m` and the atomic-embedding
  infinite-volume limit `infVolLaw m` coincide as field laws for `m > m_PW`. -/
  pw_eq_infVol : ∀ m : ℝ, m_PW < m → pwLaw m = infVolLaw m
  /-- `[G, Prop 5.1]`: `infVolLaw m` satisfies the exterior DLR conditional equation on `D`. -/
  infVolLaw_cond_eq : ∀ (m : ℝ), m_PW < m →
    ∀ (D : hG.Domain) (F : TemperedField → ℝ), hG.IsInteriorTest D F →
      ∀ (E : Set TemperedField), hG.IsExteriorEvent D E →
        ∫ ω in E, F ω ∂(infVolLaw m).toMeasure =
          ∫ ω in E, hG.condKernel D m (hG.traceMap D ω) F ∂(infVolLaw m).toMeasure
  /-- `[G, (5.1)]`: same-mass mutual local equivalence of `infVolLaw m` and every enclosing
  torus law `T_{L,m}` (`k ≥ chartEnclosing U`) on bounded charts `U` for `m > m_PW` (cross-mass
  equivalence is derived in Lean via exponential tilt). -/
  infVolLaw_chart_equiv_torus : ∀ (m : ℝ), m_PW < m →
    ∀ (U : hG.Chart) (k : ℕ), hG.chartEnclosing U ≤ k →
      ∀ (E : Set TemperedField), hG.IsChartEvent U E →
        ((infVolLaw m).toMeasure E = 0 ↔ (S.torusLaw k m).toMeasure E = 0)

/-- Model-independent standard analytical inputs absent from Mathlib:
(1) Bochner--Minlos--Levy continuity / Prokhorov compactness on `𝓢'(ℝ³)` from
    uniform `L¹ + L²` variance control;
(2) Prokhorov sequential compactness on `𝓢'(ℝ³) × ℝ` from weakly convergent first
    marginals and uniformly bounded first absolute moment in the real coordinate.
The joint exponential-tilt identification, trace transport compatibility, local normality
transfer, and analytic continuation of conditional kernels are all proved in Lean. -/
structure StandardAnalysisInputs where
  /-- Minlos--Levy continuity theorem on `𝓢(ℝ³)`: a family of centered `L²` probability laws
  on `TemperedField` whose variances are uniformly bounded by `C (‖f‖₁² + ‖f‖₂²)` is tight,
  and every sequence in it admits a weakly convergent subsequence in `FieldLaw`. -/
  minlos_levy_tight : ∀ {ι : Type*} (μ : ι → FieldLaw) (C : ℝ),
    (∀ i f, MemLp (fun ω : TemperedField => ω f) 2 (μ i).toMeasure) →
    (∀ i f, fieldMean (μ i) f = 0) →
    (∀ i f, fieldVar (μ i) f ≤
      C * ((∫ x : E3, |f x|) ^ 2 + ∫ x : E3, (f x) ^ 2)) →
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

/-- Full conclusion of Theorem 1.1 (`\label{main}`), including the abstract's pointwise
a.e. decay corollary at large distances (`1 ≤ ‖x‖`) and the shape-uniform lower bound `(3.2)`. -/
def Theorem1Conclusion (S : Phi4Setup) (fStar : RealTest) : Prop :=
  ∃ G : E3 → ℝ,
    let A := cubeAverage G
    let V (r : ℝ) (hr : 0 < r) := fieldVar S.criticalLaw (dilateTest r hr fStar)
    RepresentsCovDensity S.criticalLaw G ∧
    (∀ (r : ℝ) (hr : 0 < r),
      0 < A r ∧ 0 < V r hr ∧
      MemLp (fun ω : TemperedField => ω (dilateTest r hr fStar)) 2 S.criticalLaw.toMeasure) ∧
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
            (-1 / 2 : ℝ) * fieldFourthCumulant S.criticalLaw
              (dilateTest r hr f₁) (dilateTest r hr f₂)
              (dilateTest r hr f₃) (dilateTest r hr f₄)) ∧
    -- Two-sided fourth cumulant scaling (1.2)
    (∀ f₁ f₂ f₃ f₄ : RealTest,
      IsProfile f₁ → IsProfile f₂ → IsProfile f₃ → IsProfile f₄ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (r : ℝ) (hr : 0 < r),
          let D := -(fieldFourthCumulant S.criticalLaw
            (dilateTest r hr f₁) (dilateTest r hr f₂)
            (dilateTest r hr f₃) (dilateTest r hr f₄))
          c * (V r hr) ^ 2 * min r 1 ≤ D ∧ D ≤ C * (V r hr) ^ 2 * min r 1) ∧
    IsTightMeasureSet
      {m : Measure TemperedField |
        ∃ (r : ℝ) (hr : 1 ≤ r),
          m = (rescaledFieldLaw S.criticalLaw r
                (lt_of_lt_of_le zero_lt_one hr)
                (Real.sqrt (V r (lt_of_lt_of_le zero_lt_one hr))) : Measure TemperedField)} ∧
    (∀ ν : FieldLaw,
      IsAccumulationLaw S.criticalLaw
        (fun r => if hr : 0 < r then Real.sqrt (V r hr) else 1) ν →
      ∀ g₁ g₂ g₃ g₄ : RealTest,
        IsNonzeroNonnegCompactTest g₁ → IsNonzeroNonnegCompactTest g₂ →
        IsNonzeroNonnegCompactTest g₃ → IsNonzeroNonnegCompactTest g₄ →
        fieldFourthCumulant ν g₁ g₂ g₃ g₄ < 0)

/-- Full conclusion of Lemma 4.1 (`\label{covariance}`): Euclidean invariance and reflection
positivity across every plane for `criticalLaw` and for every accumulation law of
`X_R / √A(R)` as `R → ∞`. -/
def Lemma2Conclusion (S : Phi4Setup) : Prop :=
  IsEuclideanInvariant S.criticalLaw ∧
  IsReflectionPositive S.criticalLaw ∧
  ∀ (G : E3 → ℝ), RepresentsCovDensity S.criticalLaw G →
    ∀ (ν : FieldLaw),
      IsAccumulationLaw S.criticalLaw (fun r => Real.sqrt (cubeAverage G r)) ν →
      IsEuclideanInvariant ν ∧ IsReflectionPositive ν

/-- Full conclusion of Lemma 4.2 (exclusion of a local Coulomb limit): no accumulation law
of `X_R / √A(R)` as `R → ∞` has a radial displacement covariance density `k(|x|)` with
`k(t) = a₀ / t` a.e. on `(0, b₀)` for `a₀, b₀ > 0`. -/
def Lemma3Conclusion (S : Phi4Setup) : Prop :=
  ∀ (G : E3 → ℝ), RepresentsCovDensity S.criticalLaw G →
    ∀ (ν : FieldLaw),
      IsAccumulationLaw S.criticalLaw (fun r => Real.sqrt (cubeAverage G r)) ν →
      ∀ (k : ℝ → ℝ), RepresentsCovDensity ν (fun x => k ‖x‖) →
        ¬ ∃ (a₀ b₀ : ℝ), 0 < a₀ ∧ 0 < b₀ ∧
          ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) b₀)), k t = a₀ / t


/-- **Theorem 1.1** (Section 1, `\label{main}`): For fixed positive coupling `λ > 0`,
a fixed reference profile `f_*`, and the critical zero-field continuum `ϕ⁴₃` law `Φ`
satisfying the cited external inputs of Zhao ([Z]), Goel 261-K ([K]), Huang ([H]),
Goel 287 ([G]), Peroni--Weber ([PW]), two model-independent standard nuclear-space
compactness hypotheses (`StandardAnalysisInputs`), and three modeling strengthenings
packaged inside `Goel287Inputs` (`torus_mesh_weak_limit` on `𝓢'(ℝ³)` beyond
`[G, Prop 3.2]` in `H⁻³(𝕋_L³)`, a single mass-independent `traceMap` across all real
masses derived in Section 4 from cross-mass equivalence, and the globally
`E(3)`-equivariant a.e.-convergent collar approximation family
`collarApprox_transport`/`collarApprox_tendsto_ae` packaging Section 4's
transported-approximation step beyond `[G, Lemma 3.3]`):
(1) `Φ` has a locally integrable displacement covariance density `G` with `0 < A(r), V_r < ∞`,
    `G(x) ≍ A(|x|)` a.e., and `V_r ≍ A(r)` for all `r > 0`;
(2) Strict two-sided infrared powers `(1.1)`: `c (R/s)^{1+ε} ≤ A(s)/A(R) ≤ C (R/s)^{3/2 - ξ}`
    for `1 ≤ s ≤ R` (and hence pointwise a.e. decay `c' |x|^{-(3/2-ξ)} ≤ G(x) ≤ C' |x|^{-(1+ε)}`
    for `|x| ≥ 1`);
(3) Shape-uniform fourth-cumulant lower bound `(3.2)` and two-sided scaling `(1.2)`:
    `-cum(X_r(f₁),...,X_r(f₄)) ≍ V_r² min(r, 1)` for all `r > 0` and any four profiles
    `f₁, f₂, f₃, f₄` (allowing repetitions and overlaps);
(4) Tightness of the laws of `X_r / √V_r` (`r ≥ 1`) on tempered distributions and strictly
    negative fourth cumulant on every quadruple of nonzero nonnegative smooth compactly
    supported tests for every accumulation law as `r → ∞`. -/
theorem theorem_1_1
    (S : Phi4Setup)
    (hZ : ZhaoInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs)
    (fStar : RealTest) (hfStar : IsProfile fStar) :
    Theorem1Conclusion S fStar := by
  sorry

/-- **Lemma 4.1** (Section 4, `\label{covariance}`): Under the cited inputs of `[Z]`, `[K]`,
`[H]`, `[G]`, `[PW]`, `StandardAnalysisInputs`, and the three modeling strengthenings in
`Goel287Inputs` (`torus_mesh_weak_limit` on `𝓢'(ℝ³)`, mass-independent `traceMap`, and
globally `E(3)`-equivariant a.e.-convergent `collarApprox_transport`/`collarApprox_tendsto_ae`),
the critical zero-field continuum `ϕ⁴₃` law is Euclidean invariant and reflection positive
across every plane (for real polynomials in smeared fields with compactly supported tests in
the open half-space), and the same holds for every accumulation law of `X_R / √A(R)` as
`R → ∞`. -/
theorem lemma_4_1
    (S : Phi4Setup)
    (hZ : ZhaoInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs) :
    Lemma2Conclusion S := by
  sorry

/-- **Lemma 4.2** (Section 4): Under the cited inputs of `[Z]`, `[K]`, `[H]`, `[G]`, `[PW]`,
`StandardAnalysisInputs`, and the three modeling strengthenings in `Goel287Inputs`
(`torus_mesh_weak_limit` on `𝓢'(ℝ³)`, mass-independent `traceMap`, and globally
`E(3)`-equivariant a.e.-convergent `collarApprox_transport`/`collarApprox_tendsto_ae`), for any
radial displacement covariance density `k` of any accumulation law of `X_R / √A(R)` as
`R → ∞`, there are no `a₀, b₀ > 0` with `k(t) = a₀ / t` almost everywhere on `(0, b₀)`. -/
theorem lemma_4_2
    (S : Phi4Setup)
    (hZ : ZhaoInputs S)
    (hK : Goel261KInputs S)
    (hH : HuangInputs S)
    (hG : Goel287Inputs S)
    (hPW : PeroniWeberInputs S hG)
    (hStd : StandardAnalysisInputs) :
    Lemma3Conclusion S := by
  sorry

end Phi4Critical.Model
end
