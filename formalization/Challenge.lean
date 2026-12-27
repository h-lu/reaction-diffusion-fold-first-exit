module
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # First exit at a reaction–diffusion fold
Haibo Lu, public edition of 24 December 2026, §2. The single file contains
all definitions. Rank zero denotes the PDE. Positive ranks count the mean.
Theorems below quantify the solutions and coefficient constructions as outputs.
-/
@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical ContDiff
set_option autoImplicit false
namespace FoldExit

/-- In X the jth stored coordinate is √qⱼ times the cosine coefficient.
The same ℓ² carrier stores entrance coordinates weighted by qⱼ^(h/2). -/
abbrev X := lp (fun _ : ℕ => ℝ) 2
/-- Fast and slow entrance fields in the isometric coordinates of Xʰ. -/
abbrev Input := X × X
/-- Slow time, slow field, fast field, in this order. -/
abbrev Exit := ℝ × X × X
/-- Sum norm of the three observations. -/
def size (y : Exit) : ℝ := |y.1| + ‖y.2.1‖ + ‖y.2.2‖
/-- A scalar reaction takes point values of u,v and the parameter. -/
abbrev Reaction := ℝ × ℝ × ℝ → ℝ
/-- Fixed length, entrance order, fast correction and slow feedback. -/
structure Model where
  L : ℝ
  h : ℕ
  H : Reaction
  g : Reaction
/-- The full fast reaction. -/
def Model.f (p : Model) : Reaction := fun (u,v,e) => u^2 - v + p.H (u,v,e)
/-- Smoothness on a neighborhood, including both signs of the parameter. -/
def regular (p : Model) (x : ℝ × ℝ × ℝ) : Prop :=
  ContDiffAt ℝ ∞ p.H x ∧ ContDiffAt ℝ ∞ p.g x
/-- (1.1), (2.1). Only the growth bound is one-sided. -/
def admissible (p : Model) : Prop :=
  0 < p.L ∧ 1 ≤ p.h ∧ ∃ C > (0 : ℝ), ∀ᶠ x in 𝓝 (0 : ℝ × ℝ × ℝ),
    regular p x ∧ (0 ≤ x.2.2 →
      |p.H x| ≤ C * (x.2.2 + |x.1 * x.2.1| + x.2.1^2 + |x.1|^3))
/-- Neumann eigenvalue of minus the Laplacian. -/
def μ (p : Model) (j : ℕ) := (j * Real.pi / p.L)^2
/-- Inhomogeneous Sobolev weight. -/
def q (p : Model) (j : ℕ) := 1 + μ p j
/-- Mean-normalized eigenfunctions on the interval centered at zero. -/
def mode (p : Model) (j : ℕ) (x : ℝ) :=
  if j = 0 then 1 else Real.sqrt 2 * Real.cos (j * Real.pi * (x+p.L/2) / p.L)
/-- Bundle square-summable coordinates. The fallback extends the map outside
its domain. All multipliers below are bounded on their indicated domains. -/
def bundle (c : ℕ → ℝ) : X := if hc : Memℓp c 2 then ⟨c,hc⟩ else 0
/-- Physical cosine coefficient of an X field. -/
def coef (p : Model) (u : X) (j : ℕ) := u j / Real.sqrt (q p j)
/-- The continuous representative of an H¹ field. -/
def value (p : Model) (u : X) (x : ℝ) := ∑' j, coef p u j * mode p j x
/-- Mean component. -/
def avg (u : X) : ℝ := u 0
/-- Spatially constant profile, with the same coordinates at every order. -/
def flat (b : ℝ) : X := bundle fun j => if j = 0 then b else 0
/-- Remove the mean. -/
def Q (u : X) := u - flat (avg u)
/-- P₀ = identity. For positive n keep exactly modes 0 through n−1. -/
def proj (n : ℕ) (u : X) : X := bundle fun j => if n = 0 ∨ j < n then u j else 0
/-- The natural inclusion of the weighted entrance space into X. -/
def down (p : Model) (u : X) : X :=
  bundle fun j => u j / (q p j ^ (((p.h : ℝ) - 1) / 2))
/-- Membership in all positive integer spectral Sobolev spaces, in X coordinates. -/
def smooth (p : Model) (u : X) : Prop :=
  ∀ k : ℕ, Summable fun j => q p j ^ k * (u j)^2
/-- H⁰ or H¹ norm on X. -/
def spatial (p : Model) (j : ℕ) (u : X) : ℝ :=
  if j = 0 then Real.sqrt (∑' i, (coef p u i)^2) else ‖u‖
/-- Neumann heat flow in physical diffusion time. -/
def heat (p : Model) (s : ℝ) (u : X) : X :=
  bundle fun j => Real.exp (-μ p j * s) * u j
/-- Δu = d in Fourier coordinates. This relation also requires Δu ∈ X. -/
def lap (p : Model) (u d : X) : Prop := ∀ j, d j = -μ p j * u j
/-- Mean-normalized projection of a spatial function into weighted coordinates. -/
def analysis (p : Model) (w : ℝ → ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (q p j) * (∫ x in -(p.L/2)..p.L/2, w x * mode p j x) / p.L
/-- Evaluate the reaction before projecting. -/
def pointwise (p : Model) (r : Reaction) (e : ℝ) (u v : X) :=
  analysis p fun x => r (value p u x, value p v x, e)
/-- Along an orbit both reactions stay in their smooth domain and give X fields. -/
def safe (p : Model) (e : ℝ) (u v : X) : Prop :=
  (∀ x ∈ Icc (-(p.L/2)) (p.L/2), regular p (value p u x, value p v x, e)) ∧
  Memℓp (pointwise p p.f e u v) 2 ∧ Memℓp (pointwise p p.g e u v) 2
/-- Fast forcing F^ε. -/
def F (p : Model) (n : ℕ) (e : ℝ) (u v : X) :=
  proj n (bundle (pointwise p p.f e u v))
/-- Slow forcing G^ε with Q after evaluation. -/
def G (p : Model) (n : ℕ) (e : ℝ) (u v : X) :=
  flat (-1) + proj n (Q (bundle (pointwise p p.g e u v)))
/-- Mild solution from time s, diffusion speed d, additive source b.
The integral is a Bochner integral in X, including at PDE rank. -/
def mild (p : Model) (n : ℕ) (d s : ℝ) (I : Set ℝ) (initial : X) (b y : ℝ → X) : Prop :=
  y s = initial ∧ ContinuousOn y I ∧ ∀ t ∈ I,
    let k := fun r => heat p (d * (t-r)) (b r)
    proj n (y t) = y t ∧ IntervalIntegrable k volume s t ∧
    y t = heat p (d * (t-s)) initial + ∫ r in s..t, k r

/-- The two fixed levels and the radii of the independent closed balls. -/
structure Box where
  b : ℝ
  ρ : ℝ
  r : ℝ
  δ : ℝ
/-- Isolating interval for the homogeneous negative local root. -/
def roots (p : Model) (b : ℝ) :=
  {a ∈ Ioo (-(2 * Real.sqrt b)) (-(Real.sqrt b / 2)) | p.f (a,b,0) = 0}
/-- u_b, with existence and isolation asserted in the conclusions. -/
def center (p : Model) (b : ℝ) := sInf (roots p b)
/-- (2.2). The slow mean is fixed and the fast input is independent. -/
def ball (p : Model) (B : Box) : Set Input :=
  {x | avg x.2 = B.b ∧ ‖x.1 - flat (center p B.b)‖ ≤ B.r ∧ ‖x.2 - flat B.b‖ ≤ B.δ}
/-- Physical-time trajectory with a proposed stopping time. -/
structure Run where
  u : ℝ → X
  v : ℝ → X
  t : ℝ
/-- (2.3)–(2.4). Continue through a positive, attained first hit.
Strict separation at all earlier times includes the initial point. -/
def first (p : Model) (B : Box) (n : ℕ) (e : ℝ) (x : Input) (z : Run) : Prop :=
  0 < z.t ∧ avg (z.u z.t) = B.ρ ∧ (∀ t ∈ Ico 0 z.t, avg (z.u t) < B.ρ) ∧
  ∃ T > z.t, (∀ t ∈ Icc 0 T, safe p e (z.u t) (z.v t)) ∧
    mild p n 1 0 (Icc 0 T) (proj n (down p x.1)) (fun t => F p n e (z.u t) (z.v t)) z.u ∧
    mild p n e 0 (Icc 0 T) (proj n (down p x.2)) (fun t => e • G p n e (z.u t) (z.v t)) z.v
/-- Observations at the actual hit, converted to slow time. -/
def Run.exit (z : Run) (e : ℝ) : Exit := (e*z.t, z.v z.t, z.u z.t)

/-! ## The invariant graph, elliptic fold and reduced contact -/

/-- Rank-local chart. A,V,Z bound the mean coordinate, slow norm and
fluctuation norm. hgt is the equilibrium value of the slow mean. -/
structure Chart where
  A : ℝ
  V : ℝ
  Z : ℝ
  fluct : ℝ → X → X
  hgt : ℝ → X → ℝ
  fold : X → ℝ
  low : X → ℝ

variable (p : Model) (n : ℕ) (g : Chart)
/-- Fast graph with prescribed mean. -/
def Chart.U (g : Chart) (a : ℝ) (v : X) := flat a + g.fluct a v
/-- A, the scalar velocity on the fast graph. -/
def speed (a : ℝ) (v : X) := avg (F p n 0 (g.U a v) v)
/-- S, the nondiffusive slow velocity on the graph. -/
def source (a : ℝ) (v : X) := G p n 0 (g.U a v) v
/-- Signed height above the minimum of the equilibrium curve. -/
def Chart.height (g : Chart) (v : X) := avg v - g.hgt (g.fold (Q v)) (Q v)
/-- U(v), extended at contact by the critical equilibrium. -/
def Chart.lower (g : Chart) (v : X) := g.U (g.low v) v
/-- S₋ on the attracting branch. -/
def slow (v : X) := G p n 0 (g.lower v) v
/-- Local domain for the retained slow variable. -/
def inside (v : X) : Prop := proj n v = v ∧ ‖v‖ < g.V ∧ ‖Q v‖ < g.Z
/-- Graph invariance (3.5), including the homogeneous slice.
Derivatives use smooth extensions off the retained space, only evaluated
on retained directions. -/
def invariantAt (a : ℝ) (v : X) : Prop :=
  let u := g.U a v
  let f := F p n 0 u v
  avg u = a ∧ proj n u = u ∧ (Q v = 0 → u = flat a) ∧ safe p 0 u v ∧
  ContDiffAt ℝ 5 (fun y : ℝ × X => g.U y.1 y.2) (a,v) ∧
  lap p u (avg f • deriv (fun b => g.U b v) a - f)
/-- The stationary curve and its unique nondegenerate local minimum. -/
def minCurve (z : X) : Prop :=
  |g.fold z| < g.A ∧ deriv (fun a => g.hgt a z) (g.fold z) = 0 ∧
  ContDiffAt ℝ 2 g.fold z ∧
  ∀ a : ℝ, |a| < g.A →
    let v := flat (g.hgt a z) + z
    inside n g v ∧ speed p n g a v = 0 ∧
    ContDiffAt ℝ 2 (fun y : ℝ × X => g.hgt y.1 y.2) (a,z) ∧
    0 < iteratedDeriv 2 (fun b => g.hgt b z) a ∧
    (a ≠ g.fold z → g.hgt (g.fold z) z < g.hgt a z)
/-- A genuine local chart, common in the mean coordinate up to the section.
The equilibrium surface is characterized in both directions. -/
def chartOK (B : Box) : Prop :=
  max B.ρ (2 * Real.sqrt B.b) < g.A ∧ B.b < g.V ∧ 0 < g.Z ∧
  g.fold 0 = 0 ∧ g.hgt 0 0 = 0 ∧
  (∀ z, proj n z = z → avg z = 0 → ‖z‖ < g.Z → minCurve p n g z) ∧
  ∀ v, inside n g v → ∀ a, |a| < g.A →
    invariantAt p n g a v ∧
    (speed p n g a v = 0 ↔ avg v = g.hgt a (Q v)) ∧
    fderiv ℝ (speed p n g a) v (flat 1) < 0
/-- The lower root at a slow field, including its endpoint convention. -/
def onLower (v : X) : Prop :=
  inside n g v ∧ |g.low v| < g.A ∧ speed p n g (g.low v) v = 0 ∧
  g.low v ≤ g.fold (Q v) ∧ 0 ≤ g.height v ∧
  (g.height v = 0 → g.low v = g.fold (Q v)) ∧
  (0 < g.height v → g.low v < g.fold (Q v) ∧ ContDiffAt ℝ 2 g.low v ∧
    deriv (fun a => speed p n g a v) (g.low v) < 0)
/-- Fix the lower selector on its whole local domain, so derivatives of U
and S₋ along the reduced orbit cannot depend on a choice off that orbit. -/
def branch : Prop :=
  ∀ v, inside n g v → ∀ a, |a| < g.A → a ≤ g.fold (Q v) →
    speed p n g a v = 0 → g.low v = a ∧ onLower p n g v
/-- A path in slow time, contact time and endpoint velocity including diffusion. -/
structure Contact where
  path : ℝ → X
  T : ℝ
  V : X

variable (r : Contact)
/-- v_* at first contact. -/
def Contact.v (r : Contact) := r.path r.T
/-- a_* at first contact. -/
def critical := g.fold (Q r.v)
/-- u_* at first contact. -/
def resting := g.U (critical g r) r.v
/-- (2.7). Strict positive height before contact and the full endpoint velocity. -/
def reduced (w : X) : Prop :=
  0 < r.T ∧ mild p n 1 0 (Icc 0 r.T) (proj n w) (fun t => slow p n g (r.path t)) r.path ∧
  (∀ t ∈ Icc 0 r.T, onLower p n g (r.path t)) ∧
  ContinuousOn (fun t => g.low (r.path t)) (Icc 0 r.T) ∧
  (∀ t ∈ Ico 0 r.T, 0 < g.height (r.path t)) ∧ g.height r.v = 0 ∧
  lap p r.v (r.V - slow p n g r.v) ∧
  HasDerivWithinAt r.path r.V (Iic r.T) r.T
/-- Normalized fast null direction. -/
def phi := deriv (fun a => g.U a r.v) (critical g r)
/-- Quadratic coefficient of the fast mean. -/
def κ := iteratedDeriv 2 (fun a => speed p n g a r.v) (critical g r) / 2
/-- A_{v,*} on field directions. -/
def Av := fderiv ℝ (speed p n g (critical g r)) r.v
/-- Drift across the fold, including Δv_*. -/
def ν := Av p n g r r.V
/-- Cubic coefficient in the same coordinate. -/
def cubic := iteratedDeriv 3 (fun a => speed p n g a r.v) (critical g r) / 6
/-- Fast-mean derivative of the slow forcing. -/
def psi := deriv (fun a => source p n g a r.v) (critical g r)
/-- Eigenvalue equation on the actual retained elliptic domain. -/
def eigen (l : ℝ) (y : X) : Prop :=
  proj n y = y ∧ lap p y (l • y - fderiv ℝ (fun u => F p n 0 u r.v) (resting g r) y)
/-- Simple critical eigenvector and gap, transversality and the outgoing side. -/
def simple (B : Box) (c : ℝ) : Prop :=
  let a := critical g r
  B.b/2 < r.T ∧ r.T < 2*B.b ∧ a < B.ρ ∧
  deriv (fun b => speed p n g b r.v) a = 0 ∧ fderiv ℝ g.height r.v r.V < 0 ∧
  avg (phi g r) = 1 ∧ eigen p n g r 0 (phi g r) ∧
  (∀ y, eigen p n g r 0 y → y = avg y • phi g r) ∧
  (∀ l y, eigen p n g r l y → y ≠ 0 → l ≠ 0 → l ≤ -c) ∧
  (∀ b ∈ Ioc a B.ρ, 0 < speed p n g b r.v)

/-- A family of actual and reduced paths. Reduced data are indexed by
the slow input alone. No equations or estimates are fields of this type. -/
structure Family where
  graph : ℕ → Chart
  red : ℕ → X → Contact
  run : ℕ → ℝ → Input → Run

variable (B : Box) (m : Family)
/-- Reduced data for a weighted entrance pair. -/
def contact (x : Input) := m.red n (down p x.2)
/-- E⁰ from a slow field in X, with the outgoing orbit at frozen v_*. -/
def base (w : X) : Exit :=
  let z := m.red n w
  (z.T, z.v, (m.graph n).U B.ρ z.v)
/-- Actual exit at a positive parameter. -/
def actual (e : ℝ) (x : Input) := (m.run n e x).exit e
/-- Realize all observations by solutions. Includes an open X-neighborhood
at fixed mean, used to differentiate the reduced PDE map in §11. -/
def realizes (e₀ : ℝ) : Prop :=
  0 < e₀ ∧ ∃ c > (0 : ℝ), ∃ d > B.δ, ∀ k : ℕ,
    chartOK p k (m.graph k) B ∧ branch p k (m.graph k) ∧
    (∀ w : X, avg w = B.b → ‖w - flat B.b‖ < d →
      reduced p k (m.graph k) (m.red k w) w ∧ simple p k (m.graph k) (m.red k w) B c) ∧
    ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 e₀, first p B k e x (m.run k e x)

/-! ## Coefficients in §2.2 and their defining problems in §§4–6 -/

/-- The Airy function and the positive magnitude of its largest zero. -/
structure Airy where
  ai : ℝ → ℝ
  ζ : ℝ
/-- Standard Ai normalization, decay and the first pole, with no numerical approximation. -/
def airyOK (A : Airy) : Prop :=
  (∀ s, HasDerivAt A.ai (deriv A.ai s) s ∧ HasDerivAt (deriv A.ai) (s*A.ai s) s) ∧
  A.ai 0 = 1 / (3 ^ (2/3 : ℝ) * Real.Gamma (2/3)) ∧ Tendsto A.ai atTop (𝓝 0) ∧
  0 < A.ζ ∧ A.ai (-A.ζ) = 0 ∧ deriv A.ai (-A.ζ) ≠ 0 ∧
  ∀ s > -A.ζ, 0 < A.ai s
/-- Inner space-time scale. -/
def η (e : ℝ) := e ^ (1/3 : ℝ)
/-- Logarithmic factor with the paper's factor 1/3. -/
def ell (e : ℝ) := Real.log (1 / η e)
/-- Airy argument scale. -/
def β := η (κ p n g r * ν p n g r)
/-- Net logarithmic correction after passage through the pole. -/
def J := Av p n g r (psi p n g r) / (2 * κ p n g r * ν p n g r) -
  cubic p n g r / (κ p n g r)^2
/-- Slow logarithmic field. -/
def Y := J p n g r • r.V + (2 * κ p n g r)⁻¹ • psi p n g r
/-- B_v at the observation section. -/
def sectionD := fderiv ℝ (g.fluct B.ρ) r.v
/-- E^ℓ, including the fast field. -/
def logTerm : Exit := (J p n g r, Y p n g r, sectionD g r B (Y p n g r))

variable (A : Airy)
/-- D, slow delay coefficient. -/
def delay := A.ζ / β p n g r
/-- E², with both fields evaluated at the displaced time. -/
def second : Exit := delay p n g r A • ((1, r.V, sectionD g r B r.V) : Exit)
/-- y_A in inner time. -/
def yA (s : ℝ) := A.ai (-β p n g r * s)
/-- Riccati solution selected by attraction. -/
def W (s : ℝ) := β p n g r / κ p n g r *
  (deriv A.ai (-β p n g r * s) / yA p n g r A s)
/-- Frozen entrance layer with the actual projected fast initial field. -/
def frozen (u w : X) (z : ℝ → X) : Prop :=
  mild p n 1 0 (Ici 0) (proj n u) (fun t => F p n 0 (z t) (proj n w)) z ∧
  (∀ t ≥ 0, safe p 0 (z t) (proj n w)) ∧ Tendsto z atTop (𝓝 (g.lower (proj n w)))
/-- F₁, derivative at fixed fields. -/
def F₁ (u v : X) := deriv (fun e => F p n e u v) 0
/-- G₁, derivative at fixed fields. -/
def G₁ (u v : X) := deriv (fun e => G p n e u v) 0
/-- Incoming equations for V₋, R₁ and K. Only positive slow times are
needed in the Bochner integral, avoiding Δw ∈ X at rough entry. -/
def incomingAt (v V R K : X) : Prop :=
  let u := g.lower v
  lap p v (V - slow p n g v) ∧ proj n R = R ∧
  lap p R (fderiv ℝ g.lower v V - F₁ p n u v -
    fderiv ℝ (fun y => F p n 0 y v) u R) ∧
  K = fderiv ℝ (fun y => G p n 0 y v) u R + G₁ p n u v
/-- Memory integral, mild first variation and finite part p_* from §4.3. -/
def finitePart (x : Input) (pStar : X) : Prop :=
  let w := proj n (down p x.2)
  ∃ z : ℝ → X, frozen p n g (down p x.1) (down p x.2) z ∧
    let memory := fun t => G p n 0 (z t) w - slow p n g w
    IntegrableOn memory (Ici 0) ∧
    ∃ K P : ℝ → X, (∀ t ∈ Ioo 0 r.T, ∃ V R, incomingAt p n g (r.path t) V R (K t)) ∧
      mild p n 1 0 (Ico 0 r.T) (∫ s in Ici 0, memory s)
        (fun t => fderiv ℝ (slow p n g) (r.path t) (P t) + K t) P ∧
      Tendsto (fun d => P (r.T-d) - (Real.log d / (4 * κ p n g r)) • psi p n g r)
        (𝓝[>] 0) (𝓝 pStar)
/-- Q−B_a m, projection along the graph tangent. -/
def transverse (a : ℝ) (v y : X) :=
  y - avg y • deriv (fun b => g.U b v) a
/-- B₁ at frozen v_*, with the diffusion term included. -/
def drift (a : ℝ) :=
  transverse g a r.v (F₁ p n (g.U a r.v) r.v) -
  fderiv ℝ (g.fluct a) r.v (r.V - slow p n g r.v + source p n g a r.v)
/-- Nondiffusive part of the stable linearization at frozen v_*. -/
def stable (a : ℝ) (y : X) :=
  transverse g a r.v (fderiv ℝ (fun u => F p n 0 u r.v) (g.U a r.v) y)
/-- Solve L_{s,*}Y_s = −B_{1,*} on QPX and read out χ_*. -/
def innerSource (χ : ℝ) : Prop :=
  let a := critical g r
  let u := resting g r
  ∃ y : X, proj n y = y ∧ avg y = 0 ∧
    lap p y (-drift p n g r a - stable p n g r a y) ∧
    χ = avg (fderiv ℝ (fun b => F p n 0 b r.v) u y + F₁ p n u r.v)
/-- The normalization common to P_A and p_A. -/
def scaleAi := 2 * Real.sqrt Real.pi * β p n g r ^ (1/4 : ℝ)
/-- The weighted integrand y_A² R_A for Z_A. -/
def airyIntegrand (pStar : X) (χ s : ℝ) :=
  let k := κ p n g r
  let PA := pStar - (Real.log (scaleAi p n g r * yA p n g r A s) / k) • psi p n g r
  let mixed := deriv (fun a => fderiv ℝ (speed p n g a) r.v r.V) (critical g r)
  let w := W p n g r A s
  (yA p n g r A s)^2 * (cubic p n g r * w^3 + s*w*mixed + Av p n g r PA + χ)
/-- C_A in (6.3), using s ↑ D and R = W(s) on the last increasing branch. -/
def polePart (pStar : X) (C : ℝ) : Prop :=
  ∃ χ, innerSource p n g r χ ∧
    let f := airyIntegrand p n g r A pStar χ
    let w := W p n g r A
    let D := delay p n g r A
    let Z := fun s => (∫ t in Iic s, f t) / (yA p n g r A s)^2
    (∀ s < D, IntegrableOn f (Iic s)) ∧ Tendsto w (𝓝[<] D) atTop ∧
    (∀ᶠ s in 𝓝[<] D, 0 < deriv w s) ∧
    Tendsto (fun s => -Z s / deriv w s +
      cubic p n g r / (κ p n g r)^2 * Real.log (w s)) (𝓝[<] D) (𝓝 C)
/-- Frozen time and slow-field quadratures with the singular terms subtracted. -/
def quadratures (pStar : X) (C T : ℝ) (v : X) : Prop :=
  let a := critical g r
  let d := B.ρ - a
  let k := κ p n g r
  let c := cubic p n g r
  let b := β p n g r
  let f := fun z => speed p n g (a+z) r.v
  let s := fun z => source p n g (a+z) r.v
  let time := fun z => 1 / f z - 1 / (k*z^2) + c / (k^2*z)
  let field := fun z => (f z)⁻¹ • (s z - s 0) - (k*z)⁻¹ • psi p n g r
  let pA := pStar - (Real.log (scaleAi p n g r * |deriv A.ai (-A.ζ)| * b / k) / k) • psi p n g r
  IntervalIntegrable time volume 0 d ∧ IntervalIntegrable field volume 0 d ∧
  T = C - 1 / (k*d) - c / k^2 * Real.log d + (∫ z in (0:ℝ)..d, time z) ∧
  v = T • r.V + pA + (Real.log d / k) • psi p n g r + ∫ z in (0:ℝ)..d, field z
/-- C_u. For each s ≤ 0 evolve B₁(a_o(s),v_*) from s to 0, then integrate.
The trajectory a_o is the actual outgoing mean in fast time. -/
def fastCorrection (v u : X) : Prop :=
  let a := critical g r
  ∃ o : ℝ → ℝ, o 0 = B.ρ ∧ Tendsto o atBot (𝓝 a) ∧
    (∀ t ≤ 0, o t ∈ Ioc a B.ρ ∧
      HasDerivWithinAt o (speed p n g (o t) r.v) (Iic 0) t) ∧
    ∃ y : ℝ → ℝ → X, (∀ s ≤ 0,
      mild p n 1 s (Icc s 0) (drift p n g r (o s)) (fun t => stable p n g r (o t) (y s t)) (y s) ∧
      ∀ t ∈ Icc s 0, avg (y s t) = 0) ∧
      IntegrableOn (fun t => y t 0) (Iic 0) ∧
      u = sectionD g r B v + ∫ t in Iic 0, y t 0
/-- E³ is fixed by the entrance, matching and outgoing problems, independently of ε. -/
def third (x : Input) (y : Exit) : Prop :=
  ∃ P C, finitePart p n g r x P ∧ polePart p n g r A P C ∧
    quadratures p n g r B A P C y.1 y.2.1 ∧ fastCorrection p n g r B y.2.1 y.2.2

/-- All four coefficients of an exit expansion. -/
structure Terms where
  E0 : Exit
  E2 : Exit
  Elog : Exit
  E3 : Exit
/-- E³ is the only slot that can see the fast input. -/
def terms (b : ℕ → Input → Exit) (x : Input) : Terms :=
  let h := m.graph n
  let z := contact p n m x
  ⟨base n B m (down p x.2), second p n h z B A, logTerm p n h z B, b n x⟩
/-- Uniform bound on coefficients, in the sum norm. -/
def Terms.bound (t : Terms) := size t.E0 + size t.E2 + size t.Elog + size t.E3
/-- Polynomial and logarithmic approximation in (2.13). -/
def Terms.approx (t : Terms) (e : ℝ) :=
  t.E0 + (η e)^2 • t.E2 + (e * ell e) • t.Elog + e • t.E3
/-- (2.11) on the full incoming interval in slow time. -/
def tracking (e₀ : ℝ) : Prop :=
  ∃ M₀ > (0 : ℝ), ∀ M ≥ M₀, ∃ C > (0 : ℝ), ∃ γ > (0 : ℝ),
    ∀ k, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 e₀,
      let z := contact p k m x
      let u := m.run k e x
      ∀ θ ∈ Icc 0 (z.T - M * (η e)^2),
        let t := θ/e
        let d := z.T - θ
        t ≤ u.t ∧ onLower p k (m.graph k) (u.v t) ∧ 0 < (m.graph k).height (u.v t) ∧
        ‖u.u t - (m.graph k).lower (u.v t)‖ ≤ C * (Real.exp (-γ*t) + e/d) ∧
        ‖u.v t - z.path θ‖ ≤ C * e * (1 + |Real.log d|)
/-- (2.12). Both C and the parameter cutoff may depend on R and σ. -/
def innerWindow (e₀ : ℝ) : Prop :=
  ∀ R > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ E ∈ Ioc 0 e₀,
    ∀ k, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 E,
      let z := contact p k m x
      let h := m.graph k
      let u := m.run k e x
      ∀ τ ∈ Icc (-R) (delay p k h z A - σ),
        let t := (z.T + (η e)^2 * τ)/e
        t ∈ Icc 0 u.t ∧
        ‖u.u t - resting h z - (η e * W p k h z A τ) • phi h z‖ ≤ C * (η e)^2 * ell e ∧
        ‖u.v t - z.v - ((η e)^2 * τ) • z.V‖ ≤ C * e * ell e
/-- Uniform fold bounds, prescribed coefficients, physical crossing speed
and the complete remainder in the product sum norm. -/
def expansion (b : ℕ → Input → Exit) (e₀ : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ k, ∀ x ∈ ball p B,
    let z := contact p k m x
    let h := m.graph k
    let t := terms p k B m A b x
    κ p k h z ∈ Icc c C ∧ ν p k h z ∈ Icc c C ∧
    third p k h z B A x (b k x) ∧ t.bound ≤ C ∧
    ∀ e ∈ Ioo 0 e₀,
      let u := m.run k e x
      (∃ a ≥ c, HasDerivAt (fun s => avg (u.u s)) a u.t) ∧
      size (u.exit e - t.approx e) ≤ C * e ^ (17/16 : ℝ)
/-- Independent small levels, then maximal radii and a common parameter
cutoff before either radius, any input, any rank or any positive ε. -/
def small (claim : Box → ℝ → Prop) : Prop :=
  ∃ l > (0 : ℝ), ∀ b ∈ Ioo 0 l, ∀ ρ ∈ Ioo 0 l,
    roots p b = {center p b} ∧ center p b ∈ Ioo (-(2 * Real.sqrt b)) (-(Real.sqrt b / 2)) ∧
    ∃ r₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ e₀ ∈ Ioo (0 : ℝ) 1,
      ∀ r' ∈ Ioc 0 r₀, ∀ δ ∈ Ioc 0 δ₀, claim ⟨b,ρ,r',δ⟩ e₀
/-- The possibility in the last sentence of Theorem 2.1, witnessed by
the PDE example f = u²−v, g = u at the end of §8. -/
def memoryExample (b : ℕ → Input → Exit) : Prop :=
  (p.H = 0 ∧ p.g = (fun x => x.1)) →
    ∃ x ∈ ball p B, ∃ y ∈ ball p B, x.2 = y.2 ∧ x.1 ≠ y.1 ∧ (b 0 x).1 ≠ (b 0 y).1
/-- All three clauses of Theorem 2.1, with a single choice of paths. -/
def passage (e₀ : ℝ) : Prop :=
  ∃ (f : Family) (a : Airy) (b : ℕ → Input → Exit),
    realizes p B f e₀ ∧ airyOK a ∧ tracking p B f e₀ ∧
    innerWindow p B f a e₀ ∧ expansion p B f a b e₀ ∧ memoryExample p B b

/-! ## Spectral resolution -/

/-- Partial derivative of a zero-parameter scalar function in u. -/
def du (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) := deriv (fun t => f (t,x.2)) x.1
/-- Partial derivative in v. -/
def dv (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) := deriv (fun t => f (x.1,t)) x.2
/-- The ordered second-derivative tests vv, uv, uu. -/
def testD (i : ℕ) (f : ℝ × ℝ → ℝ) :=
  if i = 0 then dv (dv f) else if i = 1 then du (dv f) else du (du f)
/-- Nonzero as a germ, not necessarily nonzero at entry. -/
def active (f : ℝ × ℝ → ℝ) : Prop :=
  ¬ (∀ᶠ y in 𝓝 (center p B.b,B.b), f y = 0)
/-- Definition 2.2. The two nonzero sets in the second test can be disjoint. -/
def detects (i : ℕ) : Prop :=
  let f := fun x : ℝ × ℝ => p.f (x.1,x.2,0)
  let g₀ := fun x : ℝ × ℝ => p.g (x.1,x.2,0)
  active p B (testD i g₀) ∨ (active p B (testD i f) ∧ active p B (du g₀))
/-- The least successful index, with none denoting infinity. -/
def index : Option ℕ :=
  if detects p B 0 then some 0 else if detects p B 1 then some 1
  else if detects p B 2 then some 2 else none
/-- The affine exception is local at entry and only at ε = 0. -/
def affineEntry : Prop :=
  ∃ a b : ℝ, ∀ᶠ y in 𝓝 (center p B.b,B.b), p.g (y.1,y.2,0) = a + b*y.2
/-- Reduced spectral rate r_{N,d}. -/
def rate (d : ℕ) := 1 / q p n ^ (p.h+d+1)
/-- Full exit rate including the contribution of the fast input. -/
def resolution (d : ℕ) (e : ℝ) := rate p n d + e / q p n ^ (p.h+1)
/-- Initial tail scale for synchronous comparisons. -/
def tail (j : ℕ) := q p n ^ (((j : ℝ) - p.h)/2)
/-- Uniform-in-time discrepancy through the earlier physical hit, including t = 0. -/
def sync (j : ℕ) (e : ℝ) (x : Input) :=
  let u := m.run n e x
  let v := m.run 0 e x
  sSup ((fun t => spatial p j (u.u t - v.u t) + spatial p j (u.v t - v.v t)) ''
    Icc 0 (min u.t v.t))
/-- The three exit observations and the two synchronous observations. -/
inductive Obs where
  | time | slowField | triple | syncZero | syncOne
/-- Error in one of the five observations. -/
def discrepancy (o : Obs) (e : ℝ) (x : Input) :=
  let y := actual n m e x - actual 0 m e x
  match o with
  | .time => |y.1|
  | .slowField => ‖y.2.1‖
  | .triple => size y
  | .syncZero => sync p n m 0 e x
  | .syncOne => sync p n m 1 e x
/-- Use saturation in (2.18) only. The target criteria use the uncapped scale. -/
def scale (d : ℕ) (e : ℝ) (cap : Bool) (o : Obs) :=
  let R := resolution p n d e
  let s := if cap then min 1 (R/e) else R/e
  match o with
  | .syncZero => tail p n 0 + s
  | .syncOne => tail p n 1 + s
  | _ => R
/-- Supremum comparable to a positive scale. Witnesses may depend on
rank and parameter. A smaller positive lower constant avoids attainment. -/
def twoSided (c C s : ℝ) (f : Input → ℝ) : Prop :=
  (∀ x ∈ ball p B, f x ≤ C*s) ∧ ∃ x ∈ ball p B, c*s ≤ f x
/-- Absolute PDE time loss from a deterministic rule given exactly both projections. -/
def loss (e : ℝ) (rule : X → X → ℝ) (x : Input) :=
  |rule (proj n (down p x.1)) (proj n (down p x.2)) - (actual 0 m e x).1|
/-- Both sides of (2.19), even for discontinuous or unbounded rules.
The rule for the upper bound may depend on n,e. -/
def minimax (e c C s : ℝ) : Prop :=
  (∀ rule, ∃ x ∈ ball p B, c*s ≤ loss p n m e rule x) ∧
  (∃ rule, ∀ x ∈ ball p B, loss p n m e rule x ≤ C*s)
/-- Independent rank threshold and positive parameter threshold, with
the reduced-time bound outside the positive-parameter quantifier. -/
def sharp (e₀ : ℝ) (d : ℕ) : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ N > (0 : ℕ), ∀ k ≥ N,
    twoSided p B c C (rate p k d) (fun x => |(contact p k m x).T - (contact p 0 m x).T|) ∧
    ∀ e ∈ Ioo 0 e₀,
      (∀ o, twoSided p B c C (scale p k d e true o) (discrepancy p k m o e)) ∧
      minimax p k B m e c C (resolution p k d e)

/-- The small levels and radii can depend on local vanishing neighborhoods.
The finite-index clauses apply only when d is finite. -/
def nonAffine (claim : Box → Family → ℝ → ℕ → Prop) : Prop :=
  small p fun D e₀ => (index p D = none ↔ affineEntry p D) ∧
    ∀ d, index p D = some d → ∃ f, realizes p D f e₀ ∧ claim D f e₀ d
/-- Uniform little-o for a nonnegative error on a set of inputs. -/
def uniform (K : Set Input) (err : ℕ → Input → ℝ) (τ : ℕ → ℝ) : Prop :=
  ∀ c > (0 : ℝ), ∀ᶠ i in atTop, ∀ x ∈ K, err i x ≤ c * τ i
/-- Big-O for nonnegative scales along a sequence. -/
def boundedRatio (s τ : ℕ → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ i in atTop, s i ≤ C * τ i
/-- Residual divergence of the limsup in a nonempty relatively open
subset of the entrance ball. Both subspace topologies are the Xʰ ones. -/
def residual (err : ℕ → Input → ℝ) (τ : ℕ → ℝ) : Prop :=
  ∃ U : Set ↥(ball p B), IsOpen U ∧ U.Nonempty ∧
    ∃ O : ℕ → Set ↥U, (∀ j, IsOpen (O j) ∧ Dense (O j)) ∧
      ∀ x : U, (∀ j, x ∈ O j) → ∀ M : ℝ, ∀ i : ℕ,
        ∃ k ≥ i, M < err k x.val.val / τ k
/-- (2.20)–(2.21), including both additional assertions after the display. -/
def criteria (err : ℕ → Input → ℝ) (s τ : ℕ → ℝ) : Prop :=
  (uniform (ball p B) err τ ↔ Tendsto (fun i => s i / τ i) atTop (𝓝 0)) ∧
  ((∀ x ∈ ball p B, Tendsto (fun i => err i x / τ i) atTop (𝓝 0)) ↔ boundedRatio s τ) ∧
  (boundedRatio s τ → ∀ K ⊆ ball p B, IsCompact K → uniform K err τ) ∧
  (¬ boundedRatio s τ → residual p B err τ)
/-- The smaller of the two rank products in (2.22). -/
def rankProduct (d : ℕ) (γ e : ℝ) :=
  min (n * e ^ (γ / (2 * ((p.h : ℝ) + d + 1))))
    (n * e ^ ((γ-1) / (2 * ((p.h : ℝ) + 1))))
/-- The power-target specialization for exit observations only. Positive
liminf, including +∞, is expressed by an eventual positive lower bound. -/
def powers (d : ℕ) (N : ℕ → ℕ) (e : ℕ → ℝ) (o : Obs) : Prop :=
  ∀ γ > (0 : ℝ),
    let err := fun i => discrepancy p (N i) m o (e i)
    let τ := fun i => e i ^ γ
    let prod := fun i => rankProduct p (N i) d γ (e i)
    (uniform (ball p B) err τ ↔ Tendsto prod atTop atTop) ∧
    ((∀ x ∈ ball p B, Tendsto (fun i => err i x / τ i) atTop (𝓝 0)) ↔
      ∃ c > (0 : ℝ), ∀ᶠ i in atTop, c ≤ prod i)
/-- Arbitrary joint sequences. No rate relation or monotonicity is imposed. -/
def targets (d : ℕ) : Prop :=
  ∀ (N : ℕ → ℕ) (e : ℕ → ℝ), Tendsto N atTop atTop → Tendsto e atTop (𝓝[>] 0) →
    (∀ (τ : ℕ → ℝ), Tendsto τ atTop (𝓝[>] 0) → ∀ o,
      criteria p B (fun i => discrepancy p (N i) m o (e i))
        (fun i => scale p (N i) d (e i) false o) τ) ∧
    powers p B m d N e .time ∧ powers p B m d N e .slowField ∧ powers p B m d N e .triple

/-! ## Proposition 2.5, including the affine exception -/

/-- Zero feedback and analytic fast reaction at zero parameter on a
neighborhood of the origin, with the local passage taken sufficiently small. -/
def analyticZero : Prop :=
  ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), p.g (y.1,y.2,0) = 0 ∧
    AnalyticAt ℝ (fun x : ℝ × ℝ => p.f (x.1,x.2,0)) y
/-- Sum of the three coefficient errors independent of the fast input. -/
def leading (s t : Terms) :=
  size (s.E0-t.E0) + size (s.E2-t.E2) + size (s.Elog-t.Elog)
/-- (2.23)–(2.24) including both inequalities of the joint estimate. -/
def finiteBounds (b : ℕ → Input → Exit) (e₀ : ℝ) (d : ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ k > (0 : ℕ), ∀ x ∈ ball p B,
    let s := terms p k B m A b x
    let t := terms p 0 B m A b x
    let R := rate p k d
    leading s t ≤ C*R ∧
    ∀ e ∈ Ioo 0 e₀,
      let D := C * ((η e)^2 * R + e / q p k ^ p.h + e ^ (17/16 : ℝ))
      size ((actual k m e x - actual 0 m e x) - (s.E0 - t.E0)) ≤ D ∧
      D ≤ C' * (R + e) ^ (17/16 : ℝ)
/-- (2.25). No matching lower bound and no predictor conclusion here.
The exponential refinement concerns only the indicated three coefficients. -/
def exceptional (b : ℕ → Input → Exit) (e₀ : ℝ) : Prop :=
  (∀ l > (0 : ℝ), ∃ C > (0 : ℝ), ∀ k > (0 : ℕ), ∀ x ∈ ball p B,
    leading (terms p k B m A b x) (terms p 0 B m A b x) ≤ C * q p k ^ (-l) ∧
    ∀ e ∈ Ioo 0 e₀, size (actual k m e x - actual 0 m e x) ≤
      C * (q p k ^ (-l) + e / q p k ^ (p.h+1))) ∧
  (analyticZero p → ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ k > (0 : ℕ), ∀ x ∈ ball p B,
    leading (terms p k B m A b x) (terms p 0 B m A b x) ≤ C * Real.exp (-c*k))
/-- One coefficient system, with the E³ comparison for every index. -/
def comparison (e₀ : ℝ) : Prop :=
  (index p B = none ↔ affineEntry p B) ∧
  ∃ (f : Family) (a : Airy) (b : ℕ → Input → Exit),
    realizes p B f e₀ ∧ airyOK a ∧ expansion p B f a b e₀ ∧
    (∃ C > (0 : ℝ), ∀ k > (0 : ℕ), ∀ x ∈ ball p B,
      size (b k x - b 0 x) ≤ C / q p k ^ p.h) ∧
    match index p B with
    | some d => finiteBounds p B f a b e₀ d
    | none => exceptional p B f a b e₀

/-! ## A fixed smooth input for all relative rates -/

/-- The specific model of Theorem 2.6. -/
def exampleModel (L : ℝ) (h : ℕ) : Model := ⟨L,h,0,fun (u,v,_) => u*v^2⟩
/-- Tail energy divided by twice the first omitted eigenvalue, (2.27). -/
def omega (w : X) := (spatial p 0 (w - proj n w))^2 / (2 * μ p n)
/-- Signed normalized difference, PDE minus Galerkin, at positive ε. -/
def normalized (x : Input) (e : ℝ) :=
  (omega p n (down p x.2))⁻¹ • (actual 0 m e x - actual n m e x)
/-- Its reduced counterpart for fixed rank. -/
def reducedRatio (w : X) :=
  (omega p n w)⁻¹ • (base 0 B m w - base n B m w)
/-- Finite nonnegative λ or the point at infinity. -/
def allowed (l : Option ℝ) : Prop :=
  match l with
  | some a => 0 ≤ a
  | none => True
/-- Convergence of the relative diffusion rate, allowing divergence to +∞. -/
def approaches (z : ℕ → ℝ) (l : Option ℝ) : Prop :=
  match l with
  | some a => Tendsto z atTop (𝓝 a)
  | none => Tendsto z atTop atTop
/-- x/λ sampling in (11.2), with relaxed and initial fields at the endpoints.
The factor 2 is included here for interior rates. -/
def sample (w : X) (a : ℝ) (z : ℝ → X) (l : Option ℝ) : X :=
  match l with
  | none => flat a
  | some t => if t = 0 then g.lower w else
      2 • (∫ x in Ici (0:ℝ), Real.exp (-2*x) • z (x/t))
/-- Weighted Fourier coordinates of multiplication by d₁ = 1 + e₁/√2. -/
def mixedCoords (u : X) :=
  analysis p fun x => (1 + mode p 1 x / Real.sqrt 2) * value p u x
/-- J₁ for every rate with the same frozen trajectory. The endpoint
at infinity is also specified mode by mode. -/
def response (w : X) (a : ℝ) (J₁ : Option ℝ → X) : Prop :=
  (∃ z, frozen p 0 g (flat a) w z ∧
    (∀ t > (0:ℝ), IntegrableOn (fun x => Real.exp (-2*x) • z (x/t)) (Ici 0)) ∧
    ∀ l, allowed l →
      let coords := mixedCoords p (sample g w a z l)
      Memℓp coords 2 ∧ J₁ l = Q (bundle coords)) ∧
  ∀ j, coef p (J₁ none) j = if j = 1 then a / Real.sqrt 2 else 0
/-- (11.7) on every joint sequence, including subsequences of the chosen ranks.
The derivative is a Fréchet derivative on the fixed-mean affine X space. -/
def joint (x : Input) (N : ℕ → ℕ) (L : Option ℝ → Exit) : Prop :=
  let w := down p x.2
  ∃ (D : X →L[ℝ] Exit) (J₁ : Option ℝ → X),
    HasFDerivAt (fun y => base 0 B m (w + Q y)) D 0 ∧
    response p (m.graph 0) w (avg x.1) J₁ ∧
    ∀ l, allowed l → L l = D (J₁ l) ∧
      ∀ (k : ℕ → ℕ) (e : ℕ → ℝ), Tendsto k atTop atTop → Tendsto e atTop (𝓝[>] 0) →
        approaches (fun i => e i * μ p (N (k i))) l →
        Tendsto (fun i => normalized p (N (k i)) m x (e i)) atTop (𝓝 (L l))
/-- Both iterated limits as actual inner and outer convergences, and
the two strict component distinctions, with the signs of (11.7). -/
def iterated (x : Input) (N : ℕ → ℕ) (L : Option ℝ → Exit) (e₀ : ℝ) : Prop :=
  let w := down p x.2
  let R := fun k => reducedRatio p (N k) B m w
  (∀ k, Tendsto (normalized p (N k) m x) (𝓝[>] 0) (𝓝 (R k))) ∧
  Tendsto R atTop (𝓝 (L (some 0))) ∧
  (∃ f : ℝ → Exit, (∀ e ∈ Ioo 0 e₀,
    Tendsto (fun k => normalized p (N k) m x e) atTop (𝓝 (f e))) ∧
    Tendsto f (𝓝[>] 0) (𝓝 (L none))) ∧
  (L (some 0)).1 ≠ (L none).1 ∧
  coef p (L (some 0)).2.1 1 ≠ coef p (L none).2.1 1
/-- Constant fast datum chosen first. For each desired proximity one
smooth slow field and one increasing sequence work for all limits. -/
def limits (e₀ : ℝ) : Prop :=
  ∃ f, realizes p B f e₀ ∧
    ∃ δ ∈ Ioc 0 B.r, ∀ a : ℝ, a ≠ center p B.b → |a - center p B.b| < δ →
      ∀ tol > (0 : ℝ), ∃ (v : X) (N : ℕ → ℕ) (L : Option ℝ → Exit),
        let x : Input := (flat a,v)
        x ∈ ball p B ∧ ‖v - flat B.b‖ < tol ∧ smooth p (down p v) ∧
        StrictMono N ∧ Tendsto N atTop atTop ∧
        (∀ k, 0 < N k ∧ 0 < omega p (N k) (down p v)) ∧
        joint p B f x N L ∧ iterated p B f x N L e₀

/-! ## Independent comparison targets -/

/-- Theorem 2.1. Uniform passage including the full Neumann PDE. -/
theorem theorem_2_1 (model : Model) (hyp : admissible model) :
    small model (passage model) := by sorry

/-- Theorem 2.3. All exit and synchronous observations, minimax time and reduced time. -/
theorem theorem_2_3 (model : Model) (hyp : admissible model) :
    nonAffine model (fun D f E d => sharp model D f E d) := by sorry

/-- Theorem 2.4. Sharp uniform and fixed-input criteria, compact sets and residual failure. -/
theorem theorem_2_4 (model : Model) (hyp : admissible model) :
    nonAffine model (fun D f _ d => targets model D f d) := by sorry

/-- Proposition 2.5. Coefficient comparisons for finite d and the affine exception. -/
theorem proposition_2_5 (model : Model) (hyp : admissible model) :
    small model (comparison model) := by sorry

/-- Theorem 2.6. A common smooth input for all paths and both orders of limits. -/
theorem theorem_2_6 (L : ℝ) (h : ℕ) (length : 0 < L) (order : 1 ≤ h) :
    small (exampleModel L h) (limits (exampleModel L h)) := by sorry

end FoldExit
