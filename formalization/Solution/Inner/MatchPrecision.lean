module

public import Solution.Inner.OverlapScale

public section

/-! # The prescribed error exponent at the overlap -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {E M : ℝ}
    {e a d L K : ℝ} {z : Contact} {x : Input} {y P : ℝ → X} {pStar : X} {n : ℕ}

lemma Scale.approach_rate (h : Scale e a) :
    cutoffUnit e * logWeight (cutoffUnit e ^ 2) + e*(a^60)^(-(3/2:ℝ)) ≤ 17*a^6 := by
  rw [h.order_pole]
  linarith only [h.order_log]

lemma Scale.match_distance (h : Scale e a) (hK : K*a^4 ≤ 1) :
    a^60 ∈ Icc (K*η e^2) (cutoffUnit e^2) := by
  rw [h.eta,h.cut,← pow_mul,← pow_mul]
  refine ⟨?_,h.order (by decide)⟩
  rw [show 32*2 = 4+60 by decide,pow_add,← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg h.pos.le _) hK

lemma Scale.precision (h : Scale e a) :
    e*a^6 = e^(17/16:ℝ) := by
  rw [h.parameter,← Real.rpow_natCast_mul h.pos.le,← pow_add,
    show ((96:ℕ):ℝ)*(17/16:ℝ) = ((96+6:ℕ):ℝ) by norm_num,Real.rpow_natCast]

lemma Scale.gap (h : Scale e a) (z : Contact) :
    slowTime z e (-length a) = z.T-a^60 := by
  rw [slowTime,mul_neg,h.overlap,sub_eq_add_neg]

lemma overlap_small (K : ℝ) (hb : 0 < B.b) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), K*unitOf e^4 ≤ 1 ∧ unitOf e^60 ≤ B.b/2 := by
  have h₁ : Tendsto (fun e => K*unitOf e^4) (𝓝[>] 0) (𝓝 0) := by
    simpa using (unit_tendsto.pow 4).const_mul K
  have h₂ : Tendsto (fun e => unitOf e^60) (𝓝[>] 0) (𝓝 0) := by
    simpa using unit_tendsto.pow 60
  filter_upwards [h₁.eventually_lt_const one_pos,h₂.eventually_lt_const (half_pos hb)]
    with e h₁ h₂
  exact ⟨h₁.le,h₂.le⟩

end FoldExit.Inner
