module

public import Solution.Stationary.IntegratedEvolution

@[expose] public section

/-! # The two terms in the stationary direction, with projection after inversion -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Stationary

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


def elliptic (hl : 0 < p.L) (u v w : X) :=
  inverse p ((columns p 0 u v).first hl) w

def action (hl : 0 < p.L) (u v w : X) (φ ψ : Reaction) :=
  QCLM (mulX p w (react p ψ 0 u v)) +
    (columns p 0 u v).third hl (elliptic hl u v (mulX p w (react p φ 0 u v)))

lemma stable_at_rest (h : Setup ip B m E b θ I) (hx : x ∈ ball p B) (ht : tiny p B.b b x) :
    Kernel.Stable (dissipation p B.b)
      (fun _ => (columns p 0 (rest p m x) (down p x.2)).first ip.rp.fc.fb.hL) :=
  ⟨h.W.slope,continuous_const,fun _ => rest_negative h hx ht⟩

lemma fixed.point (hf : fixed p m x) (J : Upper.Context h)
    (hx : x ∈ ball p B) (ht : tiny p B.b b x) (ha : FoldExit.allowed lam)
    (hs : 0 < s) (j : ℕ) (φ ψ : Reaction) :
    let hl := ip.rp.fc.fb.hL
    integrand hl m lam (shape hl j) (Sampling.mix hl j) φ ψ x s =
      Real.exp (-2*s) • action hl (rest p m x) (down p x.2) (Sampling.pattern p j) φ ψ := by
  intro hl
  have he : translated p m x lam s = fun _ => rest p m x :=
    funext (hf.translate J hx ha hs.le)
  unfold integrand limitValue potential observer target pulseProfile limitField
  simp only [he,observed_inverse (stable_at_rest h hx ht),action,elliptic,smul_add,
    Sampling.mix,ContinuousLinearMap.comp_apply,shape,mulXCLM_apply]

theorem fixed.formula (hf : fixed p m x) (J : Upper.Context h)
    (hx : x ∈ ball p B) (ht : tiny p B.b b x) (ha : FoldExit.allowed lam)
    (fast : Bool) (d j : ℕ) :
    let hl := ip.rp.fc.fb.hL
    effective hl m fast d lam j x = (1/2:ℝ) •
      action hl (rest p m x) (down p x.2) (Sampling.pattern p j)
        (weight p fast d p.f) (weight p fast d p.g) := by
  intro hl
  let P := weight p fast d p.f
  let R := weight p fast d p.g
  let w := action hl (rest p m x) (down p x.2) (Sampling.pattern p j) P R
  have he : effective hl m fast d lam j x =
      ∫ s in Ioi (0:ℝ), Real.exp (-2*s) • w := by
    apply integral_congr_ae
    exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
      hf.point J hx ht (ratio_allowed ha fast d) hs j P R
  rw [he,integral_smul_const,integral_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0)]
  norm_num
  rfl

end FoldExit.Stationary
