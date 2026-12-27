module

public import Solution.Inner.HeatTrial

@[expose] public section

/-! # Approximation of the slow source by the linear Airy trajectory -/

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

def freezeCost {b : ℝ} (S : StripData ip D b) (J : LagRates) (ρ M C : ℝ)
    (A : OperatorWindow ip) :=
  A.Gbound*((1+S.Y)+C*|slowSize S J ρ M A|)

lemma Window.frozen (h : Window S J q₀ n e x z r H A a M) (hs : allowed z r e a s)
    (U : SurfaceBounds ip.rp.fc C) :
    let t := fastTime z e s
    ‖G p n e (r.u t) (r.v t)-source p n (buildChart ip.rp.fc n) (avg (r.u t)) z.v‖ ≤
      freezeCost S J B.ρ M C A*a^45 := by
  intro t
  have hp := h.powers
  obtain ⟨V,q,_⟩ := h.actual (h.near hs)
  have h₁ : e ≤ a^45 := by rw [hp.parameter]; exact hp.order (by decide)
  have h₂ := (h.slow_bound hs).trans (mul_le_mul (le_abs_self _)
    (hp.order (by decide : 45 ≤ 60)) (pow_nonneg hp.pos.le _) (abs_nonneg _))
  exact (q.freeze (h.currentFrame hs) U A).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right h₁ (add_nonneg zero_le_one S.hY.le))
      (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans U.one))) A.hG.le).trans_eq
        (by unfold freezeCost; ring))

lemma source_difference {F G R ψ : X} {u j K₀ K₁ K₂ : ℝ} (he : 0 < e)
    (hf : ‖F-G‖ ≤ K₀) (hg : ‖G-R-(e*u) • ψ‖ ≤ K₁) (hq : ‖ψ‖ ≤ K₂) :
    ‖F-R-(e*j) • ψ‖ ≤ K₀+K₁+e*|u-j| * K₂ := by
  have hx : F-R-(e*j) • ψ = (F-G)+(G-R-(e*u) • ψ)+(e*(u-j)) • ψ := by
    rw [mul_sub,sub_smul]
    abel
  rw [hx]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hf hg)) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos he]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

end FoldExit.Inner
