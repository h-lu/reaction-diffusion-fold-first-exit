module

public import Solution.Inner.FlightGrowth

public section

/-! # Attainment of the observation section before the time cap -/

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

theorem Flight.terminal (h : Flight S J q₀ n e x z r H A a M w K C L R U N) :
    observedTime z r e a r.t := by
  let q := ScalarData.ofContact ip.rp.fc n z w
  let l := fastTime z e (length a)
  have hs : cutTime q z e a ≤ l := (h.observed.endpoints h.he.1).2
  refine h.observed.between h.he.1 ⟨h.reached.le,le_of_not_ge ?_⟩ le_rfl
  intro hb
  have ht := h.observed.between h.he.1 (right_mem_Icc.mpr hs) hb
  have hv : l-cutTime q z e a ≤ 32*K/a^16 := h.elapsed ht hs
  have hw : cutTime q z e a + 32*K/a^16 < l := h.limits.room_time h.estimates.coeff h.powers z
  linarith only [hv,hw]

theorem Flight.hit (h : Flight S J q₀ n e x z r H A a M w K C L R U N) :
    avg (r.u r.t) = B.ρ :=
  h.stopped.term.resolve_right (h.physical_data h.terminal).2.1.ne

lemma Flight.section (h : Flight S J q₀ n e x z r H A a M w K C L R U N) :
    B.ρ < D.R := by
  obtain ⟨s,hs,he⟩ := h.terminal
  have hp := (h.small hs).1
  rw [he,h.hit,abs_of_pos h.hρ] at hp
  exact hp

lemma Flight.segment (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (ht : t ∈ Icc (cutTime (ScalarData.ofContact ip.rp.fc n z w) z e a) r.t) :
    let g := buildChart ip.rp.fc n
    observedTime z r e a t ∧ offset g z r t ∈ Ioc (floorGap a K) (B.ρ-critical g z) ∧
      offset g z r t ^ 2 / 16 ≤ deriv (offset g z r) t := by
  have hy := h.observed.interval h.he.1 h.terminal ht
  have hz := (h.growth h.terminal h.reached.le).above ht
  exact ⟨hy,⟨hz,sub_le_sub (h.physical_data hy).2.2.1 le_rfl⟩,h.rate hy hz.le⟩

theorem Flight.transverse (h : Flight S J q₀ n e x z r H A a M w K C L R U N) :
    ∃ v ≥ B.ρ^2/64, HasDerivAt (fun y => avg (r.u y)) v r.t := by
  let g := buildChart ip.rp.fc n
  have hd := (h.physical_data h.terminal).2.2.2.2.2
  have hf : offset g z r r.t^2/16 ≤ deriv (offset g z r) r.t :=
    (h.segment (right_mem_Icc.mpr h.reached.le)).2.2
  have hb : B.ρ/2 ≤ offset g z r r.t := by
    rw [offset,h.hit]
    unfold g
    linarith only [h.hρ,(abs_le.mp h.location).2]
  refine ⟨deriv (offset g z r) r.t,le_trans ?_ hf,?_⟩
  · linarith only [pow_le_pow_left₀ (half_pos h.hρ).le hb 2]
  obtain ⟨s,hs,he⟩ := h.terminal
  have hg := h.mean_deriv hs
  rw [he] at hg
  unfold g
  rw [hd.deriv]
  exact hg

end FoldExit.Inner
