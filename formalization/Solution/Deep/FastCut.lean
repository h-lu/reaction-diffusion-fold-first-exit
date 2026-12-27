module

public import Solution.Deep.DampingIntegral

@[expose] public section

/-! # A fixed frequency cutoff for stability of the fast equation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Deep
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

structure Cut (p : Model) (L : ℝ) (n : ℕ) : Prop where
  pos : 0 < n
  small : 3*L ≤ μ p n

lemma cut_exists (hl : 0 < p.L) (L : ℝ) : ∃ n, Cut p L n := by
  obtain ⟨n,hn,hN⟩ := Wave.mu_large hl (3*L)
  exact ⟨n,hn,hN n le_rfl⟩

lemma Cut.close (H : Cut p L n) (hg : 0 < γ) {X Y Z : ℝ} (hy : 0 ≤ Y)
    (hx : γ*X ≤ γ/2*X + L*Y + Z) (h₁ : (γ+μ p n)*Y ≤ γ/2*X + L*Y + Z) :
    X + Y ≤ 6/γ*Z := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hg]
  linarith only [hx,h₁,mul_le_mul_of_nonneg_right H.small hy,mul_nonneg hg.le hy]

def gain (p : Model) (n k : ℕ) (γ : ℝ) := 6/γ * scale p n k

lemma gain_positive (p : Model) (n k : ℕ) (hg : 0 < γ) : 0 < gain p n k γ :=
  mul_pos (by positivity) (scale_pos _ _ _)

structure Driven (p : Model) (k : ℕ) (γ L T : ℝ) (u₀ : X) (U f : ℝ → X) (P : ℝ → ℝ) : Prop where
  length : 0 < p.L
  gamma : 0 < γ
  lip : 0 ≤ L
  time : 0 ≤ T
  fast : mild p 0 1 0 (Icc 0 T) u₀ f U
  cont : ContinuousOn f (Icc 0 T)
  bound : Majorant T P
  split : ∀ t ∈ Icc 0 T, ∃ w, admissibleFactor p k γ L w ∧
    ‖lower p k (f t - (-γ) • U t - mulX p w (U t))‖ ≤ P t

def forcing (p : Model) (n k : ℕ) (γ L : ℝ) (U : ℝ → X) (P : ℝ → ℝ) (t : ℝ) :=
  γ/2 * lo n (U t) + L * hi p n k (U t) + scale p n k * P t

lemma Driven.forcing_bound (H : Driven p k γ L T u₀ U f P) (hn : Cut p L n) (ht : t ∈ Icc 0 T) :
    jointBound p n k (f t - (-γ) • U t) (forcing p n k γ L U P t) := by
  obtain ⟨w,hw,he⟩ := H.split t ht
  have h' := (split_drift H.length hn.pos hw (U t)).add (jointBound.weak hn.pos he)
  rw [add_sub_cancel] at h'
  exact h'

lemma Driven.majorant (H : Driven p k γ L T u₀ U f P) (n : ℕ) :
    Majorant T (forcing p n k γ L U P) :=
  (((low_cont H.fast.2.1 n).left (half_pos H.gamma).le).plus
    ((high_cont H.fast.2.1 p n k).left H.lip)).plus (H.bound.left (scale_pos _ _ _).le)

end FoldExit.Deep
