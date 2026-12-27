module

public import Solution.Deep.ProjectedMaximum

public section

/-! # Uniform pointwise stability of the fast equation -/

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

theorem Driven.maximum (H : Driven p k γ L T u₀ U f P) (hn : Cut p L n)
    (hb : ∀ t ∈ Icc 0 T, P t ≤ C) (ht : t ∈ Icc 0 T) :
    ‖lower p k (U t)‖ ≤ gain p n k γ * ((γ+μ p n)*‖lower p k u₀‖ + C) := by
  have hm : (Icc 0 T).Nonempty := ⟨t,ht⟩
  obtain ⟨s,hs,hx⟩ := isCompact_Icc.exists_isMaxOn hm (low_cont H.fast.2.1 n).cont
  obtain ⟨r,hr,hy⟩ := isCompact_Icc.exists_isMaxOn hm (high_cont H.fast.2.1 p n k).cont
  have hc (i : ℝ) (hi' : i ∈ Icc 0 T) :
      forcing p n k γ L U P i ≤ γ/2*lo n (U s) + L*hi p n k (U r) + scale p n k*C :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hx hi') (half_pos H.gamma).le)
      (mul_le_mul_of_nonneg_left (hy hi') H.lip))
      (mul_le_mul_of_nonneg_left (hb i hi') (scale_pos _ _ _).le)
  have h₁ := (H.max_pair hn hc hs).1
  have h₂ := (H.max_pair hn hc hr).2
  have h₃ := (split_weak p n k (U t)).trans (add_le_add (hx ht) (hy ht))
  rw [gain,mul_assoc]
  apply h₃.trans
  have hg := add_pos_of_pos_of_nonneg H.gamma (mu_nonneg p n)
  refine hn.close H.gamma (hi_nn _ _ _ _) (h₁.trans ?_) (h₂.trans ?_)
  · linarith only [mul_le_mul_of_nonneg_left (lo_weak p hn.pos k u₀) hg.le,
      mul_nonneg (mu_nonneg p n) (lo_nn n u₀)]
  linarith only [mul_le_mul_of_nonneg_left (hi_weak p n k u₀) hg.le]

end FoldExit.Deep
