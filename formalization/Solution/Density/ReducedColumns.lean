module

public import Solution.Density.TerminalGain

public section

/-! # Negative-order multiplier bounds from the differentiated elliptic equation -/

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


open FoldExit.Convolution FoldExit.Correction

lemma reduced_bound (W : Sensitivity.Domain ip B m) (hr : AtRoot ip 0 v)
    (hR : Smoothing.Region ip δ) (hg : 0 < γ) (hj : j ≤ k+2)
    (hd : controls p k (rx p p.f (lowerU ip.rp.fc 0 v) v - flat (-γ)) (γ/4))
    (hf : controls p k (ry p p.f (lowerU ip.rp.fc 0 v) v) A)
    (hu : controls p k (rx p p.g (lowerU ip.rp.fc 0 v) v) C)
    (hv : controls p k (ry p p.g (lowerU ip.rp.fc 0 v) v) L) (hc : 0 ≤ C) (w : X) :
    ‖lower p j (fderiv ℝ (reaction ip) v w)‖ ≤
      (C * (2/γ*A) + L) * ‖lower p j w‖ := by
  have hl := ip.rp.fc.fb.hL
  let z := lowerD ip.rp.fc 0 v w
  have hz : ‖lower p j z‖ ≤ 2/γ*A * ‖lower p j w‖ := by
    rw [mul_assoc]
    exact ((hr.linear (proj_zero w)).inverse hl hg hd hj).trans
      (mul_le_mul_of_nonneg_left (hf.apply hl hj w) (by positivity))
  rw [(FirstVariation.differentiate_root W hr.toRootField hr.positive hR w).2]
  simp only [Columns.bottom,Columns.third,Columns.fourth,ContinuousLinearMap.comp_apply,
    QCLM_eq_Q,map_add,lower_Q,mulXCLM_apply,Dual.mul_eq hl,add_mul]
  rw [mul_assoc C]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_Q_le _).trans ((hu.apply hl hj z).trans (mul_le_mul_of_nonneg_left hz hc)))
    ((norm_Q_le _).trans (hv.apply hl hj w)))

lemma early_bound (H : Correction.Patch h) (W : Sensitivity.Domain ip B m) :
    ∃ L > (0:ℝ), ∀ {x}, x ∈ ball p B → tiny p B.b H.d x →
      early p (order p + 2) H.d L (coefficient ip (orbit m (down p x.2))) := by
  obtain ⟨A,hA,hf⟩ := H.multiplier (h.W.region.fast.partial (0,1,0))
  obtain ⟨C,hC,hu⟩ := H.multiplier (h.W.region.slow.partial (1,0,0))
  obtain ⟨L,hL,hv⟩ := H.multiplier (h.W.region.slow.partial (0,1,0))
  have hg := h.W.slope
  refine ⟨C*(2/dissipation p B.b*A)+L,by positivity,?_⟩
  intro x hx ht t hs j hj w
  have hz := H.reduced_zone 0 hx ht hs
  have h₁ := hf hz hz
  have h₂ := hu hz hz
  have h₃ := hv hz hz
  rw [self_along] at h₁ h₂ h₃
  exact reduced_bound W (H.root 0 hx hs) h.W.region hg hj (H.damped hz)
    h₁ h₂ h₃ hC.le w

lemma clock_weak (H : Correction.Patch h) (hw : B.δ < W.radius)
    (hx : x ∈ ball p B) (ht : tiny p B.b H.d x) :
    ∃ M ≥ (0:ℝ), ∀ w, |clock B m (down p x.2) w| ≤ M * ‖lower p (order p+2) w‖ := by
  obtain ⟨L,hL,hg⟩ := early_bound H W
  exact clock_bound (ball_member h.hh hw hx) ⟨H.pos,H.stop 0 hx⟩ hL.le (hg hx ht)

end FoldExit.Density
