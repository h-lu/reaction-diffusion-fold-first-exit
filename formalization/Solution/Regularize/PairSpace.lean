module

public import Solution.Kick.BothBounds

@[expose] public section

/-! # Spatial orders for two full solutions -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Regularize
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

inductive Order where
  | weak (k : ℕ)
  | strong (k : ℕ)

def Order.bound (o : Order) (p : Model) (w : X) (C : ℝ) : Prop :=
  match o with
  | .weak k => ‖lower p k w‖ ≤ C
  | .strong k => Sob p k w C

def Order.pair (o : Order) (p : Model) (u v : X) (C : ℝ) :=
  o.bound p u C ∧ o.bound p v C

def Order.rank : Order → ℕ
  | .weak k | .strong k => k

variable {o : Order}

lemma Order.nn (h : o.bound p w C) : 0 ≤ C := by
  cases o with
  | weak k => exact (norm_nonneg _).trans h
  | strong k => exact Sob.nn h

lemma Order.mono (h : o.bound p w C) (hc : C ≤ A) : o.bound p w A := by
  cases o with
  | weak k => exact le_trans h hc
  | strong k => exact Sob.mono h hc

lemma Order.mean (h : o.bound p w C) : o.bound p (Q w) C := by
  cases o with
  | weak k =>
    change ‖lower p k (Q w)‖ ≤ C
    rw [lower_Q]
    exact (norm_Q_le _).trans h
  | strong k => exact sob_Q h

lemma Order.scale (h : o.bound p w C) (ha : 0 < a) : o.bound p (a • w) (a*C) := by
  cases o with
  | weak k =>
    change ‖lower p k (a • w)‖ ≤ a*C
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left h ha.le
  | strong k => simpa only [bound,abs_of_pos ha] using sob_smul (k:=k) h a

lemma Order.zero (p : Model) (w : X) (C : ℝ) :
    (Order.weak 0).bound p w C ↔ (Order.strong 0).bound p w C := by
  simp only [bound,lower_zero,sob_zero]

lemma restore_initial (hd : 0 ≤ D)
    (hr : mild p 0 D 0 (Icc 0 T) 0 f (Injection.residual p D w U))
    (hi : U 0 = w) (hc : ContinuousOn U (Icc 0 T)) :
    mild p 0 D 0 (Icc 0 T) w f U := by
  refine ⟨hi,hc,?_⟩
  intro t ht
  obtain ⟨_,hint,heq⟩ := hr.2.2 t ht
  refine ⟨proj_zero _,hint,?_⟩
  rw [Injection.residual,sub_zero] at heq
  simp only [← heatCLM_eq_heat p _ (mul_nonneg hd ht.1),map_zero,zero_add] at heq
  rw [sub_zero]
  exact sub_eq_iff_eq_add'.mp heq

lemma actual_mild (P : Motion h x y ε T) :
    mild p 0 1 0 (Icc 0 T) (initialU p x y) (df p m x y ε) (Injection.du m x y ε) ∧
    mild p 0 ε 0 (Icc 0 T) (initialV p x y) (fun t => ε • dg p m x y ε t)
      (Injection.dv m x y ε) := by
  obtain ⟨hu,hv⟩ := (h.H.entry 0 x P.base ε P.param).stopped.mild P.live.1
  obtain ⟨hu',hv'⟩ := (h.H.entry 0 y P.perturbed ε P.param).stopped.mild P.live.2
  simp only [proj_zero] at hu hv hu' hv'
  refine ⟨restore_initial zero_le_one P.free.1 ?_ (directions P).1,
    restore_initial P.param.1.le P.free.2.1 ?_ (directions P).2.1⟩
  · simp only [Injection.du,errU,proj_zero,hu.1,hu'.1,initialU]
  · simp only [Injection.dv,errV,proj_zero,hv.1,hv'.1,initialV]

end FoldExit.Regularize
