module

public import Solution.Stationary.PreparedData

@[expose] public section

/-! # Noncancellation on a mode when a coefficient is active at the constant entry -/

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


open FoldExit.Homogeneous FoldExit.Curvature

def state (p : Model) (B : Box) : State := (center p B.b,B.b,0)

def detectedAtCenter (p : Model) (B : Box) (φ ψ : Reaction) :=
  ψ (state p B) ≠ 0 ∨ dx p.g (state p B) * φ (state p B) ≠ 0

def numerator (p : Model) (B : Box) (φ ψ : Reaction) (j : ℕ) :=
  (μ p j - dx p.f (state p B)) * ψ (state p B) + dx p.g (state p B) * φ (state p B)

lemma modal_test (hl : 0 < p.L) (ip : IncomingParams p) (m : Family)
    (hh : detectedAtCenter p B φ ψ) :
    ∃ j > 0, weightAt ip B m j ≠ 0 ∧ numerator p B φ ψ j ≠ 0 := by
  have hw := (eventually_gt_atTop 0).and (weight_nonzero hl ip B m)
  by_contra! hc
  obtain ⟨j,hj,hj'⟩ := hw.exists
  obtain ⟨k,⟨hk,hk'⟩,hlt⟩ := (hw.and
    ((frequency_limit hl).eventually (eventually_gt_atTop (μ p j)))).exists
  have h₁ := hc j hj hj'
  have h₂ := hc k hk hk'
  unfold numerator at h₁ h₂
  have hz : (μ p k - μ p j) * ψ (state p B) = 0 := by linarith only [h₁,h₂]
  have he := (mul_eq_zero.mp hz).resolve_left (sub_pos.mpr hlt).ne'
  rw [he,mul_zero,zero_add] at h₁
  exact hh.elim (fun h => h he) (fun h => h h₁)

lemma flat_product (hl : 0 < p.L) (hf : regularOn φ δ) (hr : Range p δ C 0 (flat a) (flat b))
    (w : X) :
    mulX p w (react p φ 0 (flat a) (flat b)) = φ (a,b,0) • w := by
  rw [scalar_reaction hl hf hr,mulX_comm,mulX_flat p hl]

lemma modal_balance (J : Upper.Context h) (w : X) (j : ℕ) :
    let u := flat (center p B.b)
    let v := flat B.b
    (μ p j - dx p.f (state p B)) * elliptic ip.rp.fc.fb.hL u v w j = w j := by
  have hc := center_range h.H h.W.region h.hh J.fast.le J.slow.le
  have ht : tiny p B.b b (centerPair p B) := by
    simp [tiny,centerPair,h.near.pos.le]
  have hz := stable_at_rest h (center_mem J) ht
  simp only [rest,centerPair,down_flat h.hh,(Memory.lower_at_flat J.box.layer).2] at hz
  have he := inverse_balance hz p w j
  intro u v
  let z := elliptic ip.rp.fc.fb.hL u v w
  change μ p j * z j - mulX p (react p (dx p.f) 0 u v) z j = w j at he
  rw [mulX_comm,flat_product ip.rp.fc.fb.hL (h.W.region.fast.partial (1,0,0)) hc,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,← sub_mul] at he
  exact he

lemma action_mode (J : Upper.Context h) (hf : regularOn φ h.R) (hg : regularOn ψ h.R)
    (hj : 0 < j) (w : X) :
    let u := flat (center p B.b)
    let v := flat B.b
    (μ p j - dx p.f (state p B)) * action ip.rp.fc.fb.hL u v w φ ψ j =
      numerator p B φ ψ j * w j := by
  intro u v
  have hc := center_range h.H h.W.region h.hh J.fast.le J.slow.le
  let hl := ip.rp.fc.fb.hL
  let r := mulX p w (react p φ 0 u v)
  let z := elliptic hl u v r
  have hr := modal_balance J r j
  have he : r = φ (state p B) • w := flat_product hl hf hc w
  change (μ p j - dx p.f (state p B)) * z j = r j at hr
  rw [he,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul] at hr
  change _ * (QCLM (mulX p w (react p ψ 0 u v)) +
    QCLM (mulX p (react p (dx p.g) 0 u v) z)) j = _
  rw [lp.coeFn_add,Pi.add_apply,QCLM_eq_Q,Q_apply,ite_eq_right hj.ne',QCLM_eq_Q,Q_apply,
    ite_eq_right hj.ne',flat_product hl hg hc,mulX_comm,flat_product hl (h.W.region.slow.partial (1,0,0)) hc]
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,numerator]
  unfold state at *
  linear_combination dx p.g (center p B.b,B.b,0) * hr

end FoldExit.Stationary
