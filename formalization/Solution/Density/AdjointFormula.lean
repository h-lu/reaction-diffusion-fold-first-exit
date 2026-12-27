module

public import Solution.Density.Representation

@[expose] public section

/-! # Self-adjointness of the frozen elliptic inverse and the observed density -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Density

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


open FoldExit.Dual FoldExit.Stationary
variable {G : ℝ → X →L[ℝ] X} {U V f g : ℝ → X}
  {P : Evolution p T K G} {H : Correction.Patch h}


lemma pair_comm (p : Model) (u v : X) : pairing p u v = pairing p v u :=
  tsum_congr fun _ => mul_comm _ _

lemma pair_add (p : Model) (w u v : X) :
    pairing p w (u+v) = pairing p w u + pairing p w v := by
  simp only [pairing,L2Inner_eq_inner_invQ,inner_add_right]

lemma add_pair (p : Model) (u v w : X) :
    pairing p (u+v) w = pairing p u w + pairing p v w := by
  simp only [pairing,L2Inner_eq_inner_invQ,map_add,inner_add_left]

lemma cross_lap {u' v' : X} (hu : lap p u (-u')) (hv : lap p v (-v')) :
    pairing p u' v = pairing p u v' := by
  refine tsum_congr fun j => ?_
  have h₁ := hu j
  have h₂ := hv j
  simp only [lp.coeFn_neg,Pi.neg_apply,neg_mul,neg_inj] at h₁ h₂
  rw [coef,coef,coef,coef,h₁,h₂]
  ring

lemma pair_mul (hl : 0 < p.L) (w u v : X) :
    pairing p (mulX p w u) v = pairing p u (mulX p w v) := by
  simpa only [pairing,proj_zero] using mulX_proj_selfAdjoint hl 0 w u v (proj_zero _) (proj_zero _)

lemma elliptic_symm (hl : 0 < p.L) (hz : Kernel.Stable γ (fun _ => (columns p 0 u v).first hl))
    (w z : X) :
    pairing p (elliptic hl u v w) z = pairing p w (elliptic hl u v z) := by
  have he := cross_lap (inverse_lap hz p w) (inverse_lap hz p z)
  rw [add_pair,pair_add,Columns.first,mulXCLM_apply,mulXCLM_apply,pair_mul hl] at he
  exact (add_right_cancel he).symm

lemma clock_Q (hw : Member W v) (w : X) : clock B m v (QCLM w) = clock B m v w := by
  obtain ⟨P⟩ := hw.linearized
  rw [clock_eq hw P]
  simp only [timeD,smul_apply,ContinuousLinearMap.comp_apply,
    QCLM_eq_Q,Q_idem]

def adjoint (hl : 0 < p.L) (u v z : X) :=
  elliptic hl u v (mulX p (react p (dx p.g) 0 u v) z)

def sumField (hl : 0 < p.L) (u v z : X) (φ ψ : Reaction) :=
  mulX p (react p ψ 0 u v) z + mulX p (react p φ 0 u v) (adjoint hl u v z)

lemma action_pair (hl : 0 < p.L) (hz : Kernel.Stable γ (fun _ => (columns p 0 u v).first hl))
    (hw : Member W v) (hr : represents p (clock B m v) z) (w : X) (φ ψ : Reaction) :
    clock B m v (action hl u v w φ ψ) = pairing p w (sumField hl u v z φ ψ) := by
  rw [action,Columns.third,ContinuousLinearMap.comp_apply,mulXCLM_apply,map_add,
    clock_Q hw,clock_Q hw,hr,hr,sumField,pair_add,adjoint]
  congr 1
  · rw [mulX_comm,pair_mul hl]
  rw [pair_mul hl,elliptic_symm hl hz,mulX_comm p w,pair_mul hl]
  rfl

end FoldExit.Density
