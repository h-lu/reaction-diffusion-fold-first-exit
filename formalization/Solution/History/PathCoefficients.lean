module

public import Solution.History.HistoryComparison

@[expose] public section

/-! # Smooth transverse projection and parameter derivative along the history -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.History
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
open FoldExit.FiniteValue
variable {d₀ : RangeData h}
variable {z : Contact} {ι : Type} {D' : Type} [NormedAddCommGroup D']
  {U₁ U₂ : Test d₀ → X}
variable {s₀ : ι → ℝ} {V₁ V₂ Y₁ Y₂ : ι → X} {c₁ c₂ : ι → ℝ} {rank : ι → ℕ}
open FoldExit.ExitData FoldExit.AiryPole
open FoldExit.PoleData
variable {D₁ D₂ : ℝ → ℝ}
variable {J : Quadrature.Bounds d₀}
variable {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  {f₁ f₂ : ℝ → W₀}
open FoldExit.Quadrature
variable {o : ℝ → ℝ} {Z₀ : ℝ → ℝ → X} {z₀ : Test d₀}
open FoldExit.Outgoing
variable {D₀' : Tracks d₀ f}
variable (D : Tracks d₀ f)

abbrev stateU (i : Past d₀) (k : ℕ) := face ip k (i.state k) (i.height D k)
abbrev stateT (i : Past d₀) (k : ℕ) := tangentMap ip.rp.fc k (i.height D k) (i.state k)
abbrev stateM (φ : Reaction) (i : Past d₀) (k : ℕ) := react p φ 0 (stateU D i k) (i.state k)

lemma in_range (i : Past d₀) (J : Bounds d₀) (k : ℕ) :
    Range p h.R ip.R_inc 0 (stateU D i k) (i.state k) :=
  face_range h.W.region (D.frame J i.z k i.nonpos)

lemma path_multiplier (J : Bounds d₀) (hf : regularOn φ h.R) :
    SmoothPair p Past.cost (fun i : Past d₀ => stateM D φ i i.rank) (fun i => stateM D φ i 0) :=
  reaction_pair h.W.region hf (fast_pair ip.rp.fc (past_inputs D J) (past_floor d₀))
    (slow_pair (past_inputs D J)) (fun i => in_range D i J i.rank) (fun i => in_range D i J 0)

lemma path_tangent (J : Bounds d₀) :
    SmoothPair p Past.cost (fun i : Past d₀ => stateT D i i.rank) (fun i => stateT D i 0) :=
  tangent_pair ip.rp.fc (past_inputs D J) (past_floor d₀)

lemma path_parameter (J : Bounds d₀) (i : Past d₀) (k : ℕ) :
    F₁ p k (stateU D i k) (i.state k) = proj k (stateM D (de p.f) i k) := by
  rw [F₁,deriv_F_e ip.rp.fc.fb.hL k (face_safe (D.frame J i.z k i.nonpos))]
  rfl

lemma param_pair (J : Bounds d₀) :
    SmoothPair p Past.cost
      (fun i : Past d₀ => F₁ p i.rank (stateU D i i.rank) (i.state i.rank))
      (fun i => F₁ p 0 (stateU D i 0) (i.state 0)) := by
  have hv := (path_multiplier D J (h.W.region.fast.partial (0,0,1))).project (past_floor d₀)
  exact hv.congr (fun i => (path_parameter D J i i.rank).symm)
    (fun i => by rw [path_parameter D J,proj_zero])

lemma path_derivative (J : Bounds d₀) (i : Past d₀) (k : ℕ) (w : X) :
    fderiv ℝ (fun u => FoldExit.F p k 0 u (i.state k)) (stateU D i k) w =
      proj k (specMul p (stateM D (dx p.f) i k) w) := by
  rw [fderiv_F_u_eq_mulX ip.rp.fc.fb.hL k (face_safe (D.frame J i.z k i.nonpos)),
    mul_eq ip.rp.fc.fb.hL]
  rfl

end FoldExit.History
