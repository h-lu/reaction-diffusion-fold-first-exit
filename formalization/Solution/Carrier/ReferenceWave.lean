module

public import Solution.Carrier.PairedTones

@[expose] public section

/-! # An explicit reference field and its time derivative -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Carrier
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

def signal (hl : 0 < p.L) (w : X) (n j : ℕ) (α ε t : ℝ) :=
  waveAmp p n α • mulXCLM p hl w (pulse p n j (ε*μ p n*t))

def speedPacket (p : Model) (n j : ℕ) (s : ℝ) :=
  Packets.packet p n j (-Real.exp (-s)) (-(μ p (n+j) / μ p n) * driftRate p n j s)

def velocity (hl : 0 < p.L) (w : X) (n j : ℕ) (α ε t : ℝ) :=
  (ε*μ p n*waveAmp p n α) • mulXCLM p hl w (speedPacket p n j (ε*μ p n*t))

lemma signal_eq (hl : 0 < p.L) (hh : 1 ≤ p.h) (hn : 0 < n) (w : X) (j : ℕ) (α : ℝ)
    (he : 0 < ε) (ht : 0 ≤ t) :
    signal hl w n j α ε t = mulXCLM p hl w (packet p false n j α ε t) := by
  have hm := mu_pos hl hn
  have hs := mul_nonneg (mul_pos he hm).le ht
  have hx := heat_pulse (H:=p.h) (j:=j) (α:=α) hl hh hn hs
  rw [show ε*μ p n*t/μ p n = ε*t by field_simp] at hx
  simp only [signal,packet,Injection.speed,Bool.false_eq_true,ite_false,hx,map_smul,waveAmp]

lemma signal_cont (hl : 0 < p.L) (w : X) (n j : ℕ) (α ε : ℝ) :
    Continuous (signal hl w n j α ε) :=
  ((mulXCLM p hl w).continuous.comp
    ((pulse_continuous p n j).comp ((continuous_const (y:=ε*μ p n)).mul continuous_id))).const_smul (waveAmp p n α)

lemma velocity_cont (hl : 0 < p.L) (w : X) (n j : ℕ) (α ε : ℝ) :
    Continuous (velocity hl w n j α ε) := by
  unfold velocity speedPacket Packets.packet driftRate
  fun_prop

lemma pulse_deriv (p : Model) (n j : ℕ) (s : ℝ) :
    HasDerivAt (pulse p n j) (speedPacket p n j s) s := by
  have h₁ := (hasDerivAt_id' s).neg.exp
  have h₂ := ((hasDerivAt_id' s).const_mul (-(μ p (n+j) / μ p n))).exp
  refine ((h₁.smul_const (tone p n)).add (h₂.smul_const (tone p (n+j)))).congr_deriv ?_
  simp only [speedPacket,Packets.packet,driftRate,mul_neg,neg_mul,Pi.neg_apply,mul_one]
  rw [mul_comm (Real.exp _)]

lemma signal_deriv (hl : 0 < p.L) (w : X) (n j : ℕ) (α ε t : ℝ) :
    HasDerivAt (signal hl w n j α ε) (velocity hl w n j α ε t) t := by
  have hd := (pulse_deriv p n j (ε*μ p n*t)).scomp t ((hasDerivAt_id' t).const_mul (ε*μ p n))
  refine (((mulXCLM p hl w).hasFDerivAt.comp_hasDerivAt t hd).const_smul
    (waveAmp p n α)).congr_deriv ?_
  simp only [velocity,mul_one,map_smul,smul_smul]
  rw [mul_comm]

end FoldExit.Carrier
