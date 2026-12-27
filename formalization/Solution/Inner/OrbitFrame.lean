module

public import Solution.Inner.DriftResponse

@[expose] public section

/-! # Comparison of the actual state and the backward frozen frame -/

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
variable {R σ L U P : ℝ} {ψ : X}
variable {T : ℝ}
variable {N : ℝ} {q : ScalarData} {g : Chart}
open MeasureTheory FoldExit.Outgoing
variable {k c l : ℝ} {f : ℝ → ℝ} {G₀ : ℝ → X}
variable {o : ℝ → ℝ} {Q : ℝ}
variable {Z : ℝ → ℝ → X} {fc : FoldChartParams p}

def frameCost {b : ℝ} (S : StripData ip D b) (J : LagRates)
    (ρ M U K N : ℝ) (H : SpatialWindow ip) (A : OperatorWindow ip) :=
  1+|orbitCost K N (flightCost S J ρ M A U)|+|slowSize S J ρ M A|+|lapFactor S J ρ M H A|

lemma frame_cost {b : ℝ} (S : StripData ip D b) (J : LagRates)
    (ρ M U K N : ℝ) (H : SpatialWindow ip) (A : OperatorWindow ip) :
    let l := frameCost S J ρ M U K N H A
    1 ≤ l ∧ orbitCost K N (flightCost S J ρ M A U) ≤ l ∧ slowSize S J ρ M A ≤ l ∧
      lapFactor S J ρ M H A ≤ l := by
  generalize hf : frameCost S J ρ M U K N H A = l
  unfold frameCost at hf
  generalize orbitCost K N (flightCost S J ρ M A U) = x₁ at *
  generalize slowSize S J ρ M A = x₂ at *
  generalize lapFactor S J ρ M H A = x₃ at *
  have := abs_nonneg x₁
  have := abs_nonneg x₂
  have := abs_nonneg x₃
  have := le_abs_self x₁
  have := le_abs_self x₂
  have := le_abs_self x₃
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma Flight.close_frame (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (ho : Orbit p n (buildChart ip.rp.fc n) z B o)
    (ht : t ∈ Icc (flightStart ip n z w e a) r.t)
    (hv : Actual ip n e (r.u t) (r.v t) V S.Y) :
    CloseFrame ip n z (o (t-r.t)) e (r.u t) (r.v t) V S.Y
      (frameCost S J B.ρ M U K N H A*a^12) := by
  have hf := h.physical_data (h.segment ht).1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := frame_cost S J B.ρ M U K N H A
  have hm := zero_le_one.trans h₁
  have ha := h.powers.pos
  have he : e ≤ a^12 := h.powers.parameter.trans_le (h.powers.order (by decide))
  refine ⟨hv,Frame.interval h.red h.section (ho.maps (sub_nonpos.mpr ht.2)),
    he.trans (le_mul_of_one_le_left (by positivity) h₁),?_,?_⟩
  · rw [Prod.norm_def]
    exact max_le ((h.orbit_distance hP ho ht).trans
      (mul_le_mul_of_nonneg_right h₂ (pow_nonneg ha.le _)))
      (hf.2.2.2.2.1.trans (mul_le_mul h₃ (h.powers.order (by decide)) (pow_nonneg ha.le _) hm))
  have hl : Real.sqrt (η e) ≤ a^12 := by
    rw [h.powers.eta,show a^32=(a^16)^2 by ring,Real.sqrt_sq (pow_nonneg ha.le _)]
    exact h.powers.order (by decide)
  exact (h.diffusion hf.1 h.uniform hv).trans (mul_le_mul h₄ hl (Real.sqrt_nonneg _) hm)

end FoldExit.Inner
