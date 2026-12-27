module

public import Solution.Inner.QuadratureValues

@[expose] public section

/-! # Relative speed error along the observed flight -/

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

def flightRatio (K d : ℝ) := 128*K^2*|d|

lemma speed_relative {v f₀ : ℝ} (ha : 0 < a) (hk : 0 < K) (hb : floorGap a K < b)
    (hf : b^2/8 ≤ f₀) (hv : |v-f₀| ≤ d*a^60) :
    |f₀⁻¹*v-1| ≤ flightRatio K d*a^28 := by
  have hp : 0 < floorGap a K := by unfold floorGap; positivity
  have h₀ := hp.trans hb
  have h₁ := (div_pos (sq_pos_of_pos h₀) (by norm_num : (0:ℝ) < 8)).trans_le hf
  have h₂ : (a^16/(4*K))^2/8 ≤ f₀ :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le hb.le 2) (by norm_num)).trans hf
  rw [inv_mul_eq_div,div_sub_one h₁.ne',abs_div,abs_of_pos h₁,div_le_iff₀ h₁]
  unfold flightRatio
  refine hv.trans ((mul_le_mul_of_nonneg_right (le_abs_self d) (pow_nonneg ha.le 60)).trans ?_)
  exact le_trans (le_of_eq (by field_simp; ring)) (mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ 128*K^2*|d| * a^28 by positivity))

def flightStart (ip : IncomingParams p) (n : ℕ) (z : Contact) (w : X) (e a : ℝ) :=
  cutTime (ScalarData.ofContact ip.rp.fc n z w) z e a

def rateRatio (p : Model) (n : ℕ) (g : Chart) (z : Contact) (r : Run) (t : ℝ) :=
  (frozenSpeed p n g z (offset g z r t))⁻¹ * deriv (offset g z r) t

lemma Flight.active (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (ht : t ∈ Icc (flightStart ip n z w e a) r.t) :
    let g := buildChart ip.rp.fc n
    offset g z r t ∈ Ioc 0 (lastGap g z B) ∧ DifferentiableAt ℝ (offset g z r) t ∧
      |rateRatio p n g z r t-1| ≤ flightRatio K (flightCost S J B.ρ M A U)*a^28 := by
  intro g
  obtain ⟨ho,hb,_⟩ := h.segment ht
  have hk := h.estimates.coeff.pos
  have ha := h.powers.pos
  have hp : 0 < floorGap a K := by unfold floorGap; positivity
  have hx : offset g z r t ∈ Ioc 0 (lastGap g z B) := ⟨hp.trans hb.1,hb.2⟩
  have hf := h.point.lower h.rates h.chart h.location h.section_small (Ioc_subset_Icc_self hx)
  exact ⟨hx,(h.physical_data ho).2.2.2.2.2.differentiableAt,
    speed_relative ha hk hb.1 hf.2 (h.flight_error h.surface ho)⟩

end FoldExit.Inner
