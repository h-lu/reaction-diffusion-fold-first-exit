module

public import Solution.Crossing.RisingInterval

@[expose] public section

/-! # A rising interval with a uniform lower and upper time span -/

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

def mean (r : Run) (t : ℝ) := avg (r.u t)
def speedAt (p : Model) (n : ℕ) (e : ℝ) (r : Run) (t : ℝ) :=
  avg (F p n e (r.u t) (r.v t))

structure Ramp (p : Model) (B : Box) (n : ℕ) (e : ℝ) (r : Run) (s δ : ℝ) : Prop where
  time : s < r.t
  hit : mean r r.t = B.ρ
  duration : η e*(r.t-s) ∈ Icc (δ/4) (radius+2)
  deriv : ∀ t ∈ Icc s r.t, HasDerivAt (mean r) (speedAt p n e r t) t
  speed : ∀ t ∈ Icc s r.t, η e^2/16 ≤ speedAt p n e r t

lemma flight_ramp (f : Flight S J q₀ n e x z r G₀ H a M w K C L R U N₀)
    (hd : ‖r.v (fastTime z e (-1))-z.v‖ ≤ D₁*η e^2)
    (hy : 1 ≤ Y) (hc : sourceCost S H U D₁ ≤ Y^2/16)
    (hδ : 0 < δ) (hs : -1 ≤ s) (hs' : δ/2 ≤ pole ip n z-s) (ha : a^16 ≤ δ/4)
    (hb : Y*η e < offset (buildChart ip.rp.fc n) z r (fastTime z e s)) :
    Ramp p B n e r (fastTime z e s) δ := by
  let q := ScalarData.ofContact ip.rp.fc n z w
  have he := f.he.1
  have hp := eta_positive he
  have hm := (fastTime_monotone z he).monotone
  have hx : δ/4 ≤ poleCut q a-s := by
    change δ/2 ≤ q.pole-s at hs'
    unfold poleCut
    linarith only [ha,hs']
  have ht := (hm (show s ≤ poleCut q a by linarith only [hx,hδ])).trans_lt f.reached
  have h₁ := rising f hd (zero_lt_one.trans_le hy) hc ⟨hm hs,ht.le⟩ hb
  have ho (t : ℝ) (ht : t ∈ Icc (fastTime z e s) r.t) :=
    (flight_slow f hd ⟨(hm hs).trans ht.1,ht.2⟩).1
  refine ⟨ht,f.hit,⟨?_,?_⟩,?_,?_⟩
  · rw [← fast_span z he] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (sub_le_sub f.reached.le le_rfl) hp.le)
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (hm hs) _) hp.le).trans (flight_span f)
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := ho t ht
    exact f.mean_deriv hs
  intro t ht
  have h₂ := h₁.above ht
  have hr := h₁.lower t ht h₂.le
  rw [(f.physical_data (ho t ht)).2.2.2.2.2.deriv] at hr
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le
    ((le_mul_of_one_le_left hp.le hy).trans h₂.le) 2) (by norm_num)).trans hr

end FoldExit.Crossing
