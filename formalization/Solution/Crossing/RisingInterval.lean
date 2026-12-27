module

public import Solution.Crossing.FlightDuration

@[expose] public section

/-! # Growth on the outgoing branch from a fixed multiple of the Airy scale -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Crossing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Transport.Paths h l e σ}
open FoldExit.Transport FoldExit.AiryPole FoldExit.AiryAsymp
variable {G₀ : SpatialWindow ip} {a U D₁ δ ξ τ : ℝ} {q : ScalarData} {g : Chart}
variable {Q : PassageBox ip B m E}
variable {N₀ R₀ : ℝ}

def sourceCost (S : StripData ip D B.b) (H : OperatorWindow ip) (U D₁ : ℝ) :=
  H.Fbound*((1+S.Y)+U*travelCost H B.b D₁)

lemma rising_rate (f : Flight S J q₀ n e x z r G₀ H a M w K C L R U N₀)
    (hd : ‖r.v (fastTime z e (-1))-z.v‖ ≤ D₁*η e^2)
    (hy : 0 < Y) (hc : sourceCost S H U D₁ ≤ Y^2/16)
    (ht : t ∈ Icc (fastTime z e (-1)) r.t)
    (hb : Y*η e ≤ offset (buildChart ip.rp.fc n) z r t) :
    let g := buildChart ip.rp.fc n
    offset g z r t^2/16 ≤ deriv (offset g z r) t := by
  intro g
  obtain ⟨ho,hv⟩ := flight_slow f hd ht
  obtain ⟨hn,_,hu,hf,_,ha⟩ := f.physical_data ho
  obtain ⟨V,hq,_⟩ := f.actual hn
  have hp := eta_positive f.he.1
  have he : e ≤ η e^2 := by
    simpa only [← pow_succ,eta_cube f.he.1] using mul_le_of_le_one_right (sq_nonneg (η e))
      (show η e ≤ 1 by linarith only [f.unit])
  have h₁ : |deriv (offset g z r) t-speed p n g (avg (r.u t)) z.v| ≤
      sourceCost S H U D₁*η e^2 := by
    rw [ha.deriv]
    refine (hq.freeze_speed hf f.surface H).trans ?_
    unfold sourceCost
    rw [mul_assoc H.Fbound,add_mul]
    have := S.hY
    exact mul_le_mul_of_nonneg_left (add_le_add
      ((mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1+S.Y)).trans_eq (mul_comm _ _))
      ((mul_le_mul_of_nonneg_left hv (zero_le_one.trans f.surface.one)).trans_eq
        (mul_assoc _ _ _).symm)) H.hF.le
  have h₂ : offset g z r t ∈ Icc 0 (B.ρ-critical g z) :=
    ⟨(mul_pos hy hp).le.trans hb,sub_le_sub hu le_rfl⟩
  have hl := (f.point.lower f.rates f.chart f.location f.section_small h₂).2
  change offset g z r t ^ 2 / 8 ≤ speed p n g (critical g z+offset g z r t) z.v at hl
  rw [show critical g z+offset g z r t = avg (r.u t) by unfold offset; ring] at hl
  change Y*η e ≤ offset g z r t at hb
  linarith only [hl,(abs_le.mp h₁).1,mul_le_mul_of_nonneg_right hc (sq_nonneg (η e)),
    pow_le_pow_left₀ (mul_pos hy hp).le hb 2]

lemma rising (f : Flight S J q₀ n e x z r G₀ H a M w K C L R U N₀)
    (hd : ‖r.v (fastTime z e (-1))-z.v‖ ≤ D₁*η e^2)
    (hy : 0 < Y) (hc : sourceCost S H U D₁ ≤ Y^2/16)
    (hs : s ∈ Icc (fastTime z e (-1)) r.t)
    (hb : Y*η e < offset (buildChart ip.rp.fc n) z r s) :
    Growth (offset (buildChart ip.rp.fc n) z r) (Y*η e) s r.t := by
  have ht {y : ℝ} (h : y ∈ Icc s r.t) : y ∈ Icc (fastTime z e (-1)) r.t :=
    ⟨hs.1.trans h.1,h.2⟩
  exact ⟨hs.2,mul_pos hy (eta_positive f.he.1),hb,
    fun _ h => (f.physical_data (flight_slow f hd (ht h)).1).2.2.2.2.2.differentiableAt,
    fun _ h => rising_rate f hd hy hc (ht h)⟩

end FoldExit.Crossing
