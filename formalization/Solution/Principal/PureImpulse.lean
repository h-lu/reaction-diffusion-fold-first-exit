module

public import Solution.Principal.LostMass

@[expose] public section

/-! # Exact normalization for the leading heat square -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Principal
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

def packet (p : Model) (fast : Bool) (n j : ℕ) (α ε t : ℝ) :=
  heat p (Injection.speed fast ε*t) (down p (wave p p.h n j α))

def discount (p : Model) (fast : Bool) (d n : ℕ) :=
  if fast then 1 else (μ p n^d)⁻¹

def core (p : Model) (φ : Reaction) (ε : ℝ) (r : Run) (fast : Bool) (d n j : ℕ) (α t : ℝ) :=
  let z := packet p fast n j α ε t
  (discount p fast d n / 2) • mulX p (react p φ ε (r.u t) (r.v t)) (mulX p z z)

lemma frequency_pos (hl : 0 < p.L) (hn : 0 < n) (fast : Bool) (he : 0 < ε) :
    0 < frequency p fast n ε :=
  mul_pos (speed_pos fast he) (mu_pos hl hn)

lemma normalizer (hl : 0 < p.L) (hn : 0 < n) (ha : 0 < α) (he : 0 < ε)
    (fast : Bool) (d : ℕ) :
    (unitChange p fast d p.h n α ε)⁻¹ * (discount p fast d n / 2) *
      (2 * height p p.h n α ^ 2) = frequency p fast n ε / ε := by
  have hm := mu_pos hl hn
  have hh : 0 < height p p.h n α := div_pos ha (Real.sqrt_pos.mpr (pow_pos (q_pos p n) _))
  cases fast <;> simp only [unitChange,Separation.mass,discount,frequency,Injection.speed,
    Bool.false_eq_true,ite_false,ite_true] <;> field_simp

lemma core_scaled (hl : 0 < p.L) (hh : 1 ≤ p.h) (hn : 0 < n) (ha : 0 < α)
    (he : 0 < ε) (ht : 0 ≤ t) (fast : Bool) (d j : ℕ) (φ : Reaction) (r : Run) :
    let a := frequency p fast n ε
    (unitChange p fast d p.h n α ε)⁻¹ • core p φ ε r fast d n j α t =
      (a/ε) • mulX p (react p φ ε (r.u t) (r.v t)) (Packets.square p n j (a*t)) := by
  intro a
  have hm := mu_pos hl hn
  have hp := frequency_pos hl hn fast he
  have hw := Packets.pulse_square (H:=p.h) (j:=j) (α:=α) hl hh hn (mul_nonneg hp.le ht)
  dsimp only at hw
  rw [show frequency p fast n ε*t/μ p n = Injection.speed fast ε*t by
    unfold frequency; field_simp] at hw
  rw [core,packet,hw,← mulXCLM_apply p hl,map_smul,smul_smul,smul_smul,
    normalizer hl hn ha he,mulXCLM_apply]

def modeled (hl : 0 < p.L) (φ : Reaction) (ε : ℝ) (r : Run) (T a : ℝ) (j : ℕ) :=
  concentrate ε a (pulseProfile (shape hl j) (along p φ ε r T a))

lemma core_estimate (hl : 0 < p.L) (hh : 1 ≤ p.h) (hn : 0 < n) (ha : 0 < α)
    (he : 0 < ε) (ht : t ∈ Icc 0 T) (hk : 2 ≤ k)
    (hf : ‖react p φ ε (r.u t) (r.v t)‖ ≤ A) (fast : Bool) (d j : ℕ) :
    let a := frequency p fast n ε
    ‖lower p k ((unitChange p fast d p.h n α ε)⁻¹ • core p φ ε r fast d n j α t -
      modeled hl φ ε r T a j t)‖ ≤ cost p 0*A*spill p n j ε a t := by
  dsimp only
  have hp := frequency_pos hl hn fast he
  rw [core_scaled hl hh hn ha he ht.1,modeled,concentrate,pulseProfile,along,Coupling.atTime,
    mul_div_cancel_left₀ _ hp.ne',clip_eq ht,← smul_sub,map_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos hp he)]
  refine (mul_le_mul_of_nonneg_left (freeze_defect hl hf hk n j _) (div_pos hp he).le).trans_eq ?_
  unfold spill
  ring

end FoldExit.Principal
