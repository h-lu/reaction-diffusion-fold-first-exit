module

public import Solution.Inner.FlightHeat

public section

/-! # The slow interval from the matching point up to the real hit -/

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

lemma Flight.interval (h : Flight S J q₀ n e x z r H A a M w K C L R U N) :
    let l := e*flightStart ip n z w e a
    let b := e*r.t
    let u := fun θ => r.v (θ/e)
    mild p n 1 l (Icc l b) (u l) (actualG p n r e) u ∧
      ContinuousOn (actualG p n r e) (Icc l b) ∧
      b-l ∈ Icc (0:ℝ) (2*a^60) ∧ b-l ≤ e*(32*K/a^16) := by
  intro l b u
  have he := h.he.1
  let q := ScalarData.ofContact ip.rp.fc n z w
  let s := poleCut q a
  obtain ⟨t,ht,ht'⟩ := h.terminal
  have hs : allowed z r e a s := h.observation
  have hst : s ≤ t := (fastTime_monotone z he).le_iff_le.mp (h.reached.le.trans_eq ht'.symm)
  have hf := h.slow_interval hs ht hst
  have h₁ : slowTime z e s = l := (mul_div_cancel₀ _ he.ne').symm
  have h₂ : slowTime z e t = b := by unfold b; rw [← ht',fastTime,mul_div_cancel₀ _ he.ne']
  dsimp only at hf
  rw [h₁,h₂] at hf
  refine ⟨hf.1,hf.2.1,hf.2.2,?_⟩
  unfold b l
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (h.elapsed h.terminal h.reached.le) he.le

lemma Flight.initial_field (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hz : HeatBounds p z (psi p n (buildChart ip.rp.fc n) z) w a Y)
    (hd : d ∈ Icc (0:ℝ) (2*a^60)) :
    let t := flightStart ip n z w e a
    ∃ v₀, ‖r.v t-z.v-v₀‖ ≤ fieldEnvelope K (envelope K C)*e*a^6 ∧
      ‖heat p d v₀-v₀‖ ≤ e*(3*Y*a^9) := by
  intro t
  let q := ScalarData.ofContact ip.rp.fc n z w
  let s := poleCut q a
  let g := buildChart ip.rp.fc n
  have hh := h.matches.2
  rw [fieldError_eq (ip := ip) h.he.1,div_le_iff₀ h.he.1] at hh
  have ht : e*t-z.T = η e^2*s := by
    unfold t flightStart cutTime fastTime slowTime
    rw [mul_div_cancel₀ _ h.he.1.ne',add_sub_cancel_left]
  have hl := h.estimates.log_allowed h.range h.control (right_mem_Icc.mpr h.matches.1.jet.span.1)
  refine ⟨(e*t-z.T) • z.V+e • (w+q.logTerm e s • psi p n g z),?_,
    hz.trial h.powers hd (h.powers.clock z h.observation.1) hl⟩
  rw [ht]
  exact hh.trans_eq (by ring)

end FoldExit.Inner
