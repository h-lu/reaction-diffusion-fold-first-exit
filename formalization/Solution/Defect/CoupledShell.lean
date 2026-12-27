module

public import Solution.Defect.IntegratedDefect

@[expose] public section

/-! # A bounded energy envelope and a vanishing approximation for both fields -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Defect
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.LocalFlow FoldExit.Tails FoldExit.Dual FoldExit.Leakage
open FoldExit.Span FoldExit.Shift FoldExit.Sensitivity FoldExit.Injection
open FoldExit.Deep FoldExit.Kick FoldExit.Kernel FoldExit.Convolution MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {W : Sensitivity.Domain ip B m} {r : Run}
  {u v w z u₀ v₀ : X} {U V f g : ℝ → X} {R S : ℝ → ℝ}
  {e l h₁ : ℕ → ℝ} {ys : ℕ → Input} {N : ℕ → ℕ} {fast : Bool}
  {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X}
  {P₁ P₂ : ℕ → ℝ → X →L[ℝ] X}
variable {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}
variable {hl : 0 < p.L}
open FoldExit.Coupling FoldExit.FirstVariation FoldExit.SmoothInput
variable {φ : Reaction} {lam : Option ℝ} {r₀ : ℝ} {ts : ℕ → ℝ}
variable {φ₀ : ℕ → ℕ}
open FoldExit.Background
variable {ψ : Reaction} {Z : X →L[ℝ] X}
open FoldExit.Principal
variable {z₀ : ℝ × ℝ} {u' v' ξ η : X}
variable {w' : X} {c₀ : ℝ}
open FoldExit.Expansion
variable {D₀ : ℝ}
variable {A₀ : Damped.Constants h x}
open FoldExit.Damped FoldExit.Homogeneous
open FoldExit.Packets hiding packet
variable {hγ : 0 < γ} {z₁ : ℕ → X}
open FoldExit.Carrier
variable {H₀ : Coupling.Columns} {ξ₀ η₀ ρ₀ : X} {a₀ c₁ D₁ D₂ : ℝ}
variable {Y₁ Y₂ : ℕ → ℝ → ℝ} {ω₀ : ℕ → ℝ}

def slowC (h : Setup ip B m E b θ I) := 2*Injection.slowCost (dissipation p B.b) h.L

lemma slowC_pos (h : Setup ip B m E b θ I) : 0 < slowC h :=
  mul_pos (by norm_num) (Injection.slowCost_pos h.W.slope h.W.bound.pos)

def departure (A : Damped.Constants h x) (y : Input) (n j : ℕ) (α ε T t : ℝ) :=
  diffSize ip.rp.fc.fb.hL m x y n j α ε t +
    pairCost p 1 * transientError A n j α ε T t + slowC h * (waveAmp p n α / μ p n)

def combined (A : Damped.Constants h x) (y : Input) (n j : ℕ) (α ε T t : ℝ) :=
  (1 + A.L) * shell p m x y ε n α t + departure A y n j α ε T t

abbrev errors (A : Damped.Constants h x) (j : ℕ) (α τ : ℝ) (N : ℕ → ℕ) (e : ℕ → ℝ) (i : ℕ) :=
  departure A (waves p false x j α (N i)) (N i) j α (e i) (τ/e i)

abbrev sums (A : Damped.Constants h x) (j : ℕ) (α τ : ℝ) (N : ℕ → ℕ) (e : ℕ → ℝ) (i : ℕ) :=
  combined A (waves p false x j α (N i)) (N i) j α (e i) (τ/e i)

lemma Series.small (P : Series A₀ j d α τ N e) :
    Vanishing τ e (units p N α) (errors A₀ j α τ N e) :=
  (P.response.add (P.transient.mul (pair_pos p one_pos).le) P.scale).add
    (P.first.mul (slowC_pos h).le) P.scale

lemma shell_square (P : Perturbation h x y ε T false p.h n j α) (A : Damped.Constants h x) :
    mass ε T (fun t => shell p m x y ε n α t ^ 2) ≤
      Separation.mass p p.h n α * (heightC A * shellCost h) := by
  have ha : 0 ≤ waveAmp p n α := height_nn _ _ _ P.amp
  have hc := mul_nonneg (heightC_pos A).le ha
  have hh := shell_major P
  have ht := mass_mono P.param.1.le P.time (sq_major hh) (hh.left hc)
    (fun t ht => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (shell_bound P A.smooth ht) (hh.nn _ ht))
  rw [mass_left] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left (shell_mass P) hc).trans_eq
    (by unfold waveAmp Separation.mass; ring))

lemma Series.bound (P : Series A₀ j d α τ N e) :
    BoundedSq τ e (units p N α) (sums A₀ j α τ N e) := by
  have hh : BoundedSq τ e (units p N α) (fun i =>
      shell p m x (waves p false x j α (N i)) (e i) (N i) α) := by
    refine ⟨P.ready.mono fun _ hi => shell_major hi.wave,_,
      mul_pos (heightC_pos A₀) (shellCost_pos h),?_⟩
    filter_upwards [P.ready,P.scale.ready] with i hi hc
    rw [rms2,inv_mul_le_iff₀ hc.2]
    exact shell_square hi.wave A₀
  exact (hh.mul (add_pos one_pos A₀.lip)).add P.small.bounded P.scale

end FoldExit.Defect
