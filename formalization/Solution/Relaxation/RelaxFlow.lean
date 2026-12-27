module

public import Solution.Regularize.SlowConvergence

@[expose] public section

/-! # An auxiliary damped trajectory on a compact slow interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Relaxation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
open FoldExit.Regularize
variable {z₁ z₂ : ℝ → X}

def relaxSource (ε : ℝ) (f U : ℝ → X) (t : ℝ) := (-1:ℝ) • U t + f (ε*t)

structure Follows (p : Model) (ε τ : ℝ) (f U : ℝ → X) : Prop where
  pos : 0 < ε
  time : 0 < τ
  cont : ContinuousOn f (Icc 0 τ)
  path : mild p 0 1 0 (Icc 0 (τ/ε)) 0 (relaxSource ε f U) U

lemma scaled_mem (he : 0 < ε) (ht : t ∈ Icc 0 (τ/ε)) : ε*t ∈ Icc 0 τ :=
  ⟨mul_nonneg he.le ht.1,(le_div_iff₀' he).mp ht.2⟩

lemma scale_cont (he : 0 < ε) (hf : ContinuousOn f (Icc 0 τ)) :
    ContinuousOn (fun t => f (ε*t)) (Icc 0 (τ/ε)) :=
  hf.comp (continuousOn_const.mul continuousOn_id) (fun _ => scaled_mem he)

lemma follows_exists (p : Model) (he : 0 < ε) (ht : 0 < τ) (hf : ContinuousOn f (Icc 0 τ)) :
    ∃ U, Follows p ε τ f U := by
  let A : ℝ → X →L[ℝ] X := fun _ => (-1:ℝ) • ContinuousLinearMap.id ℝ X
  obtain ⟨U,hU⟩ := variation_compact p 0 (div_pos ht he).le (proj_zero 0)
    (show ContinuousOn A _ from continuousOn_const) (scale_cont he hf) (fun _ _ _ => proj_zero _)
  exact ⟨U,he,ht,hf,hU⟩

lemma Follows.source (P : Follows p ε τ f U) :
    ContinuousOn (relaxSource ε f U) (Icc 0 (τ/ε)) :=
  (P.path.2.1.const_smul (-1:ℝ)).add (scale_cont P.pos P.cont)

lemma Follows.bound (P : Follows p ε τ f U) (hc : 0 ≤ C)
    (hb : ∀ s ∈ Icc 0 τ, ‖f s‖ ≤ C) (ht : t ∈ Icc 0 (τ/ε)) : ‖U t‖ ≤ 2*C := by
  have hx := damped one_pos hc P.path P.source (fun s hs => by
    rw [relaxSource,add_sub_cancel_left]
    exact (hb _ (scaled_mem P.pos hs)).trans (le_add_of_nonneg_left (by positivity))) ht
  rwa [norm_zero,mul_zero,zero_add,div_one] at hx

lemma frozen (h : lap p z (-w)) (ht : 0 ≤ T) :
    mild p 0 1 0 (Icc 0 T) z (fun _ => w) (fun _ => z) := by
  refine mild_of_hasDerivAt_lap (y:=fun _ => z) ht continuousOn_const continuousOn_const
    (fun _ _ => proj_zero _) ?_
  intro t _ j
  have hj := h j
  rw [lp.coeFn_neg,Pi.neg_apply] at hj
  rw [← hj,neg_add_cancel]
  exact hasDerivAt_const _ _

lemma Follows.approx (P : Follows p ε τ f U) (hz : lap p z (-w))
    (hs : 0 ≤ s) (ht : t ∈ Icc s (τ/ε)) (ha : 0 ≤ A)
    (hh : ∀ r ∈ Icc s t, ‖f (ε*r) - (z+w)‖ ≤ A) :
    ‖U t-z‖ ≤ Real.exp (-(1/2)*(t-s))*‖U s-z‖ + 2*A := by
  have ht' := hs.trans ht.1
  have hm := Incoming.mild_sub (mild_mono P.path (Icc_subset_Icc_right ht.2)) (frozen hz ht')
  have hr := mild_restrict_right zero_le_one hs ht.1 hm
  have hc : ContinuousOn (fun r => relaxSource ε f U r - w) (Icc s t) :=
    (P.source.mono (Icc_subset_Icc hs ht.2)).sub continuousOn_const
  have hx := damped one_pos ha hr hc (fun r hr' => by
    simp only [relaxSource,neg_smul,one_smul]
    rw [show -U r + f (ε*r) - w - -(U r-z) = f (ε*r) - (z+w) by abel]
    exact (hh r hr').trans (le_add_of_nonneg_left (by positivity))) (right_mem_Icc.mpr ht.1)
  rwa [div_one] at hx

end FoldExit.Relaxation
