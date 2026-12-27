module

public import Solution.Inner.WindowData

@[expose] public section

/-! # Slow displacement on the entire stopped observation interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp

def slowSize {b : ℝ} (S : StripData ip D b) (J : LagRates) (ρ M : ℝ) (A : OperatorWindow ip) :=
  let C := lagConstants ip D J S.hI.le S.hY.le
  60*trackBound S C ρ + M + 2*actualRate A b

lemma Window.near (h : Window S J q₀ n e x z r H A a M) (hs : allowed z r e a s) :
    nearby e z r (fastTime z e s) := h.powers.in_window hs.1 hs.2

lemma Window.slow_bound (h : Window S J q₀ n e x z r H A a M) (hs : allowed z r e a s) :
    ‖r.v (fastTime z e s) - z.v‖ ≤ slowSize S J B.ρ M A * a^60 := by
  let C := lagConstants ip D J S.hI.le S.hY.le
  let K := trackBound S C B.ρ
  let θ := z.T-a^60
  have hx : θ ∈ Icc (B.b/4) z.T :=
    ⟨by unfold θ; linarith only [h.dist,h.red.lo],sub_le_self _ (pow_nonneg h.powers.pos.le _)⟩
  have ht : θ ≤ z.T-trackingCut S J B.ρ * η e^2 :=
    sub_le_sub_left (h.powers.match_distance h.cutoff).1 _
  have h₁ := (h.tracking C le_rfl (θ := θ) ⟨by linarith only [hx.1,h.hb.1],ht⟩).2.2.2.2
  have h₂ := ((h.uniform.near h.red).2 θ hx).1
  have h₃ := h.variation (h.near h.init_time) (h.near hs)
    ((fastTime_monotone z h.he.1).monotone (abs_le.mp hs.1).1)
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left (h.powers.width z h.init_time.1 hs.1)
    (actualRate_pos A h.hb.1).le)
  have heq : z.T-θ = a^60 := sub_sub_cancel _ _
  rw [heq,mul_assoc] at h₁
  rw [heq] at h₂
  rw [show fastTime z e (-length a) = θ/e by rw [fastTime,h.powers.gap]] at h₄
  have h₅ := h₁.trans (mul_le_mul_of_nonneg_left (h.powers.log_cost.trans
    (mul_le_mul_of_nonneg_left (h.powers.order (by decide : 60 ≤ 84)) (by norm_num)))
    (trackBound_pos S C B.ρ).le)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (r.v (θ/e)) _).trans
    ((add_le_add h₄ ((norm_sub_le_norm_sub_add_norm_sub _ (z.path θ) _).trans
      (add_le_add h₅ h₂))).trans_eq ?_)
  unfold slowSize
  dsimp only [C]
  ring

end FoldExit.Inner
