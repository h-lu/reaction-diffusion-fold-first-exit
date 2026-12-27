module

public import Solution.Inner.FlightScale

public section

/-! # The actual offset is increasing on the remaining observed interval -/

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

lemma Flight.rate (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (ht : observedTime z r e a t) (hb : floorGap a K ≤ offset (buildChart ip.rp.fc n) z r t) :
    let g := buildChart ip.rp.fc n
    offset g z r t^2/16 ≤ deriv (offset g z r) t := by
  intro g
  have hk := h.estimates.coeff.pos
  have ha := h.powers.pos
  have he := h.limits.cost ha hk hb
  have hp : 0 < floorGap a K := by unfold floorGap; positivity
  have hd : offset g z r t ∈ Icc 0 (B.ρ-critical g z) :=
    ⟨hp.le.trans hb,sub_le_sub (h.physical_data ht).2.2.1 le_rfl⟩
  have hl : offset g z r t^2/8 ≤ frozenSpeed p n g z (offset g z r t) :=
    (h.point.lower h.rates h.chart h.location h.section_small hd).2
  have hv := (abs_le.mp ((h.flight_error h.surface ht).trans he)).1
  unfold g at hl ⊢
  linarith only [hl,hv]

theorem Flight.growth (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (ht : observedTime z r e a t)
    (hs : cutTime (ScalarData.ofContact ip.rp.fc n z w) z e a ≤ t) :
    let g := buildChart ip.rp.fc n
    let s := cutTime (ScalarData.ofContact ip.rp.fc n z w) z e a
    Growth (offset g z r) (floorGap a K) s t := by
  intro g s
  have ha := h.powers.pos
  have hk := h.estimates.coeff.pos
  have hp : 0 < floorGap a K := by unfold floorGap; positivity
  have hb : floorGap a K < a^16/(2*K) := by
    unfold floorGap
    field_simp
    norm_num
  have hv {y : ℝ} (hy : y ∈ Icc s t) := h.observed.interval h.he.1 ht hy
  exact ⟨hs,hp,hb.trans_le h.offset_bounds.1,
    fun _ hy => (h.physical_data (hv hy)).2.2.2.2.2.differentiableAt,
    fun _ hy => h.rate (hv hy)⟩

lemma Flight.elapsed (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (ht : observedTime z r e a t)
    (hs : cutTime (ScalarData.ofContact ip.rp.fc n z w) z e a ≤ t) :
    t-cutTime (ScalarData.ofContact ip.rp.fc n z w) z e a ≤ 32*K/a^16 := by
  have ha := h.powers.pos
  have hk := h.estimates.coeff.pos
  exact (h.growth ht hs).elapsed.trans ((div_le_div_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 16) (by positivity) h.offset_bounds.1).trans_eq (by field_simp; ring))

end FoldExit.Inner
