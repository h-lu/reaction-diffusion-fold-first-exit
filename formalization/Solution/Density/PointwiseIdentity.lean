module

public import Solution.Density.AllPatterns

@[expose] public section

/-! # All vanishing observations force a pointwise identity at the input -/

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


open FoldExit.Separation

def gradient (p : Model) (B : Box) (m : Family) (v : X) :=
  Classical.epsilon (represents p (clock B m v))

lemma gradient_of_bound (hm : 0 ≤ M)
    (hf : ∀ w, |clock B m v w| ≤ M * ‖lower p (k+2) w‖) :
    represents p (clock B m v) (gradient p B m v) ∧ Sob p k (gradient p B m v) M := by
  obtain ⟨u,hu,hb⟩ := represent hm hf
  have hr : represents p (clock B m v) (gradient p B m v) :=
    Classical.epsilon_spec (p:=represents p (clock B m v)) ⟨u,hu⟩
  exact ⟨hr,hr.unique hu ▸ hb⟩

lemma gradient_spec (H : Correction.Patch h) (hw : B.δ < W.radius)
    (hx : x ∈ ball p B) (ht : tiny p B.b H.d x) :
    represents p (clock B m (down p x.2)) (gradient p B m (down p x.2)) := by
  obtain ⟨M,hM,hf⟩ := clock_weak H hw hx ht
  exact (gradient_of_bound hM hf).1

def propagated (hl : 0 < p.L) (B : Box) (m : Family) (v : X) :=
  adjoint hl ((m.graph 0).lower v) v (gradient p B m v)

def reduces (hl : 0 < p.L) (B : Box) (m : Family) (v : X) (φ ψ : Reaction) :=
  sumField hl ((m.graph 0).lower v) v (gradient p B m v) φ ψ = 0

theorem reduce_patterns (H : Correction.Patch h) (hw : B.δ < W.radius)
    (hx : x ∈ ball p B) (ht : tiny p B.b H.d x) (ht' : tiny p B.b b x)
    (hz : ∀ j > 0, clock B m (down p x.2)
      (action ip.rp.fc.fb.hL (rest p m x) (down p x.2) (Sampling.pattern p j) φ ψ) = 0) :
    reduces ip.rp.fc.fb.hL B m (down p x.2) φ ψ := by
  apply patterns_total ip.rp.fc.fb.hL
  intro j hj
  exact (action_pair ip.rp.fc.fb.hL (stable_at_rest h hx ht') (ball_member h.hh hw hx)
    (gradient_spec H hw hx ht) (Sampling.pattern p j) φ ψ).symm.trans (hz j hj)

lemma reduces.pointwise (he : reduces ip.rp.fc.fb.hL B m (down p x.2) φ ψ)
    (h : Setup ip B m E b θ I) (hx : x ∈ ball p B) (hf : regularOn φ h.R)
    (hg : regularOn ψ h.R) (ht : t ∈ domK p) :
    let v := down p x.2
    let z : State := (value p (rest p m x) t,value p v t,0)
    ψ z * value p (gradient p B m v) t +
      φ z * value p (propagated ip.rp.fc.fb.hL B m v) t = 0 := by
  have hh := data h hx
  have hr : Range p h.R ip.R_inc 0 (rest p m x) (down p x.2) :=
    ⟨h.W.region.cover,by rw [abs_zero]; exact h.W.region.pos.le,hh.stationary,hh.size.le⟩
  have hb := congrArg (fun w => value p w t) (show sumField ip.rp.fc.fb.hL (rest p m x)
    (down p x.2) (gradient p B m (down p x.2)) φ ψ = 0 from he)
  have hl := ip.rp.fc.fb.hL
  dsimp only [sumField] at hb
  rw [value_add hl,value_mulX hl _ _ ht,value_mulX hl _ _ ht,
    react_value hl hf hr ht,react_value hl hg hr ht] at hb
  simpa only [propagated,rest,value_zero] using hb

lemma propagated_lap (h : Setup ip B m E b θ I) (hx : x ∈ ball p B)
    (ht : tiny p B.b b x) :
    let v := down p x.2
    let u := rest p m x
    let z := propagated ip.rp.fc.fb.hL B m v
    lap p z (-(mulX p (react p (dx p.g) 0 u v) (gradient p B m v)
      + mulX p (react p (dx p.f) 0 u v) z)) :=
  inverse_lap (stable_at_rest h hx ht) p _

end FoldExit.Density
