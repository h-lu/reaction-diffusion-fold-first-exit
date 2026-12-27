module

public import Solution.Inner.FlightRatio

@[expose] public section

/-! # Integrating the relative speed error backward from the hit -/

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

lemma Flight.clock_derivative (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (T : ℝ) (ht : t ∈ Icc (flightStart ip n z w e a) r.t) :
    let g := buildChart ip.rp.fc n
    HasDerivAt (fun y => timeValue p n g z T (offset g z r y)-y) (rateRatio p n g z r t-1) t := by
  intro g
  obtain ⟨hb,hd,_⟩ := h.active ht
  have hf := h.frozen hP
  exact ((((timeMap_deriv hf.time hf.kpos hb).const_add T).comp t hd.hasDerivAt).sub
    (hasDerivAt_id' t))

def travelCost (K d : ℝ) := flightRatio K d*(32*K)

theorem Flight.clock (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (T : ℝ) (ht : t ∈ Icc (flightStart ip n z w e a) r.t) :
    let g := buildChart ip.rp.fc n
    let d := lastGap g z B
    |timeValue p n g z T (offset g z r t)-timeValue p n g z T d-(t-r.t)| ≤
      travelCost K (flightCost S J B.ρ M A U)*a^12 := by
  intro g d
  let f := fun y => timeValue p n g z T (offset g z r y)-y
  let C₀ := flightRatio K (flightCost S J B.ρ M A U)*a^28
  have ha := h.powers.pos
  have hu : 0 ≤ C₀ := by unfold C₀ flightRatio; positivity
  have hi : Icc t r.t ⊆ Icc (flightStart ip n z w e a) r.t := Icc_subset_Icc_left ht.1
  have hc : ContinuousOn f (Icc t r.t) :=
    fun _ hy => (h.clock_derivative hP T (hi hy)).continuousAt.continuousWithinAt
  have hl : ContinuousOn (fun y => C₀*y) (Icc t r.t) := continuousOn_const.mul continuousOn_id
  have hv := abs_majorant ht.2 hc hl (by
    intro y hy
    have hy' := hi (Ioo_subset_Icc_self hy)
    exact ⟨_,_,h.clock_derivative hP T hy',(hasDerivAt_id' y).const_mul C₀,
      by rw [mul_one]; exact (h.active hy').2.2⟩)
  have he : offset g z r r.t = d := by unfold offset d lastGap; rw [h.hit]
  rw [show timeValue p n g z T (offset g z r t)-timeValue p n g z T d-(t-r.t) = f t-f r.t
    by unfold f; rw [he]; ring,abs_sub_comm]
  have h₁ : r.t-t ≤ 32*K/a^16 := (sub_le_sub_left ht.1 _).trans (h.elapsed h.terminal h.reached.le)
  refine hv.trans ?_
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left h₁ hu).trans_eq (by unfold C₀ travelCost; field_simp)

end FoldExit.Inner
