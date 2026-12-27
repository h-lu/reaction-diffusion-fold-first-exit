module

public import Solution.Deep.DeepMaximum

@[expose] public section

/-! # Absorption of slow feedback with an integrable transient -/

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

def feedback (G L : ℝ) := (G*L+1)*L

lemma feedback_pos (hg : 0 < A) (hl : 0 < L) : 0 < feedback A L := by
  unfold feedback; positivity

lemma small_time (hg : 0 < A) (hl : 0 < L) (ht : 0 < T) :
    ∃ s ∈ Ioc 0 T, s * feedback A L ≤ 1/2 := by
  have hp := feedback_pos hg hl
  exact ⟨min T ((1/2)/feedback A L),⟨lt_min ht (by positivity),min_le_left _ _⟩,
    (le_div_iff₀ hp).mp (min_le_right _ _)⟩

lemma absorb (hg : 0 < A) (hl : 0 ≤ L) (ht : t * feedback A L ≤ 1/2)
    {X Y F G : ℝ} (hn : 0 ≤ X + Y)
    (hx : X ≤ A * (F + L*Y)) (hy : Y ≤ G + t*(L*(X+Y))) :
    X + Y ≤ 2 * (A*F + (A*L+1)*G) := by
  unfold feedback at ht
  linarith only [hx,mul_le_mul_of_nonneg_left hy (show 0 ≤ A*L+1 by positivity),
    mul_le_mul_of_nonneg_right ht hn]

lemma mass_offset (ht : 0 ≤ T) (ε C : ℝ) (hz : Majorant T Z) :
    mass ε T (fun t => Z t + C) = mass ε T Z + ε*T*C := by
  rw [mass,mass,intervalIntegral.integral_add (hz.integrable ht) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  ring

structure Linked (p : Model) (k : ℕ) (ε T γ L : ℝ) (u₀ : X)
    (U V f : ℝ → X) (P Z : ℝ → ℝ) : Prop where
  pos : 0 < ε
  v : ContinuousOn V (Icc 0 T)
  source : Majorant T P
  transient : Majorant T Z
  fast : Driven p k γ L T u₀ U f (fun s => L * Convolution.component p k V s + P s)
  slow : ∀ s ∈ Icc 0 T, ‖lower p k (V s)‖ ≤ Z s +
    L * (mass ε T (Convolution.component p k U) + mass ε T (Convolution.component p k V))

def sizeSum (p : Model) (k : ℕ) (ε T : ℝ) (U V : ℝ → X) :=
  mass ε T (Convolution.component p k U) + mass ε T (Convolution.component p k V)

def budget (p : Model) (k : ℕ) (ε T G L : ℝ) (u₀ : X) (P Z : ℝ → ℝ) :=
  2 * (G * (ε * ‖lower p k u₀‖ + mass ε T P) + (G*L+1)*mass ε T Z)

lemma Linked.nonneg (H : Linked p k ε T γ L u₀ U V f P Z) : 0 ≤ sizeSum p k ε T U V :=
  add_nonneg (mass_nn H.pos.le H.fast.time (majorant_norm H.fast.fast.2.1 p k))
    (mass_nn H.pos.le H.fast.time (majorant_norm H.v p k))

lemma Linked.integral (H : Linked p k ε T γ L u₀ U V f P Z) (hn : Cut p L n)
    (ht : ε*T * feedback (gain p n k γ) L ≤ 1/2) :
    sizeSum p k ε T U V ≤ budget p k ε T (gain p n k γ) L u₀ P Z := by
  have hm := majorant_norm H.v p k
  refine absorb (gain_positive _ _ _ H.fast.gamma) H.fast.lip ht H.nonneg ?_ ?_
  · have hf := H.fast.integral hn H.pos.le
    rw [mass_add _ H.fast.time (hm.left H.fast.lip) H.source,mass_left] at hf
    exact hf.trans_eq (by ring)
  have hz : Majorant T (fun _ => L * sizeSum p k ε T U V) :=
    ⟨continuousOn_const,fun _ _ => mul_nonneg H.fast.lip H.nonneg⟩
  exact (mass_mono H.pos.le H.fast.time hm (H.transient.plus hz) H.slow).trans_eq
    (mass_offset H.fast.time _ _ H.transient)

lemma Linked.pointwise (H : Linked p k ε T γ L u₀ U V f P Z) (hn : Cut p L n)
    (ht : ε*T * feedback (gain p n k γ) L ≤ 1/2) (hs : s ∈ Icc 0 T) :
    ‖lower p k (V s)‖ ≤ Z s + L * budget p k ε T (gain p n k γ) L u₀ P Z :=
  (H.slow s hs).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (H.integral hn ht) H.fast.lip))

end FoldExit.Deep
