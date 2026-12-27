module

public import Solution.Inner.FlightClock

@[expose] public section

/-! # The complete exit time expansion with its uniform error -/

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

def timeApprox (p : Model) (n : ℕ) (g : Chart) (z : Contact) (e T : ℝ) :=
  z.T + η e^2*delay p n g z standardAiry + e*ell e*FoldExit.J p n g z + e*T

def timeError (K C L N d : ℝ) :=
  timeMatchCost K C L+8*timeDensityCost N+travelCost K d

lemma Flight.entry_clock (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (hc : (ScalarData.ofContact ip.rp.fc n z w).poleLimit T) :
    let g := buildChart ip.rp.fc n
    let t := flightStart ip n z w e a
    let b := offset g z r t
    |t-(z.T/e+delay p n g z standardAiry/η e)-ell e*FoldExit.J p n g z-timeValue p n g z T b|
      ≤ (timeMatchCost K C L+8*timeDensityCost N)*a^6 := by
  intro g t b
  have hb := (h.active (left_mem_Icc.mpr h.reached.le)).1
  have hj := (h.frozen hP).time.size (Ioc_subset_Icc_self hb)
  have hn : 0 ≤ timeDensityCost N := by unfold timeDensityCost; positivity
  have hs : b ≤ 8*a^6 :=
    h.offset_bounds.2.trans (mul_le_mul_of_nonneg_left (h.powers.order (by decide)) (by norm_num))
  have hi := hj.trans (mul_le_mul_of_nonneg_left hs hn)
  rw [Real.norm_eq_abs] at hi
  have hv : |t-(z.T/e+delay p n g z standardAiry/η e)+1/(κ p n g z*b)+
      cubic p n g z/κ p n g z^2*Real.log b-ell e*FoldExit.J p n g z-T| ≤ timeMatchCost K C L*a^6 :=
    h.time_match hc
  change |accumulated (timeDensity (frozenSpeed p n g z) (κ p n g z) (cubic p n g z)) b| ≤ _ at hi
  unfold timeValue timeMap
  rw [neg_div]
  rw [abs_le] at hv hi ⊢
  constructor <;> linarith only [hv.1,hv.2,hi.1,hi.2]

lemma Scale.convert_time (h : Scale e a) (z : Contact) (g : Chart) (T t : ℝ) :
    e*t-timeApprox p n g z e T =
    e*(t-(z.T/e+delay p n g z standardAiry/η e)-ell e*FoldExit.J p n g z-T) := by
  have hp := eta_positive h.eps
  have he := h.eps
  unfold timeApprox
  rw [mul_sub e _ T,mul_sub e _ (ell e*_),
    mul_sub e t,mul_add e (z.T/e),mul_div_cancel₀ _ he.ne',
    show e*(delay p n g z standardAiry/η e)=η e^2*delay p n g z standardAiry by
      field_simp
      linear_combination -delay p n g z standardAiry * eta_cube he]
  ring

theorem Flight.exit_time (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) (hc : (ScalarData.ofContact ip.rp.fc n z w).poleLimit T) :
    let g := buildChart ip.rp.fc n
    let d := lastGap g z B
    |e*r.t-timeApprox p n g z e (timeValue p n g z T d)| ≤
      timeError K C L N (flightCost S J B.ρ M A U)*e*a^6 := by
  intro g d
  let t := flightStart ip n z w e a
  have ht := h.clock hP T (show t ∈ Icc (flightStart ip n z w e a) r.t from left_mem_Icc.mpr h.reached.le)
  have hk := h.estimates.coeff.pos
  have hn : 0 ≤ travelCost K (flightCost S J B.ρ M A U) := by
    unfold travelCost flightRatio; positivity
  have hu := ht.trans (mul_le_mul_of_nonneg_left (h.powers.order (by decide : 6 ≤ 12)) hn)
  have hv := h.entry_clock hP hc
  rw [h.powers.convert_time,abs_mul,abs_of_pos h.he.1,mul_comm _ e,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.he.1.le
  unfold timeError d g
  dsimp only [t] at hu hv
  rw [abs_le] at hu hv ⊢
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]

end FoldExit.Inner
