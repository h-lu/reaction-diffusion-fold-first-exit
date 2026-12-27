module

public import Solution.Inner.CutTime

@[expose] public section

/-! # Matching data on the uniform family of genuine paths -/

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


def offset (g : Chart) (z : Contact) (r : Run) (t : ℝ) := avg (r.u t)-critical g z

def cutTime (q : ScalarData) (z : Contact) (e a : ℝ) := fastTime z e (poleCut q a)

lemma offset_at {g : Chart} (he : 0 < e) :
    η e*scaledMean g z r e s = offset g z r (fastTime z e s) :=
  mul_div_cancel₀ _ (eta_positive he).ne'

structure Departure (S : StripData ip D B.b) (J : LagRates) (q₀ : ℝ) (n : ℕ) (e : ℝ)
    (x : Input) (z : Contact) (r : Run) (H : SpatialWindow ip) (A : OperatorWindow ip)
    (a M : ℝ) (w : X) (K C L R : ℝ) : Prop extends Arrival S J q₀ n e x z r H A a M w K C where
  jets : JetRange K C L R
  inside : a^16 ≤ R
  close : ratioCost K C L*a^15 ≤ 1/2

lemma Departure.matches (h : Departure S J q₀ n e x z r H A a M w K C L R) :
    let q := ScalarData.ofContact ip.rp.fc n z w
    let g := buildChart ip.rp.fc n
    let s := poleCut q a
    CutEstimate q e a K C L s (scaledMean g z r e) ∧
      fieldError p n g z w r e s ≤ fieldEnvelope K (envelope K C)*a^6 :=
  h.estimates.cut_estimate h.range h.control h.jets h.inside h.close

lemma Departure.offset_bounds (h : Departure S J q₀ n e x z r H A a M w K C L R) :
    let q := ScalarData.ofContact ip.rp.fc n z w
    let t := cutTime q z e a
    let g := buildChart ip.rp.fc n
    a^16/(2*K) ≤ offset g z r t ∧ offset g z r t ≤ 8*a^16 := by
  have hg := h.matches.1.gap
  rwa [offset_at h.he.1] at hg

theorem PassageBox.departure {m : Family} {E : ℝ} (P : PassageBox ip B m E)
    (hh : 1 ≤ p.h) (H : SpatialWindow ip) (A : OperatorWindow ip) :
    ∃ K ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∃ L ≥ (1:ℝ), ∃ R ∈ Ioc (0:ℝ) 1,
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n, ∀ x ∈ ball p B, ∀ y Q w,
      FirstCorrection ip m n x y Q w →
      Departure P.layer.S P.layer.J P.layer.q₀ n e x (contact p n m x) (m.run n e x)
        H A (unitOf e) P.M w K C L R := by
  obtain ⟨K,hk,C,hc,ha⟩ := P.arrival hh H A
  obtain ⟨L,hl,R,hr,j⟩ := jet_range K C hk hc
  refine ⟨K,hk,C,hc,L,hl,R,hr,?_⟩
  filter_upwards [ha,small_power 1 (by decide : 0 < 16) hr.1,
    small_power (ratioCost K C L) (by decide : 0 < 15) (by norm_num : (0:ℝ)<1/2)]
    with e he h₁ h₂ n x hx y Q w h
  rw [one_mul] at h₁
  exact ⟨he n x hx y Q w h,j,h₁.le,h₂.le⟩

end FoldExit.Inner
