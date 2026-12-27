module

public import Solution.Crossing.CompactSlope

@[expose] public section

/-! # Matching the outer time to the compact comparison interval -/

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

def beginAt (P : Paths h l e σ) (R : ℝ) := fastTime P.z' e (-R)

lemma fast_interval (z : Contact) (he : 0 < e) (hs : s ≤ t)
    (hu : T ∈ Icc (fastTime z e s) (fastTime z e t)) :
    ∃ x ∈ Icc s t, fastTime z e x = T :=
  intermediate_value_Icc hs (fun x _ => (fastTime_deriv z he x).continuousAt.continuousWithinAt) hu

lemma join_times (P : Paths h l e σ) (hr : 1 ≤ R) (hδ : δ ∈ Ioc (0:ℝ) 1)
    (he : R*η e^2 ≤ B.b/4) (q : JointStart P δ) (ha : compactSlopes ip B m e R δ A)
    (hA : 0 < A) :
    Outer P R (beginAt P R) ∧ CompactStep P (R+radius+A) (beginAt P R) (joinAt P δ) := by
  obtain ⟨hp,hb⟩ := ha P.x P.member.2
  change pole ip 0 P.z' ∈ Ioc 0 radius at hp
  have h₁ : θ/e ≤ beginAt P R := by
    apply div_le_div_of_nonneg_right _ P.param.1.le
    unfold slowTime
    linarith only [he,h.time.2,P.second.red.lo]
  have h₂ : -R ≤ pole ip 0 P.z'-δ := by
    linarith only [hp.1,hδ.2,hr]
  have h₃ : beginAt P R ≤ joinAt P δ := (fastTime_monotone P.z' P.param.1).monotone h₂
  have h₄ := radius_pos
  have h₅ := zero_lt_one.trans_le hr
  refine ⟨⟨hr,⟨h₁,h₃.trans q.before⟩,?_⟩,by positivity,h₁,h₃,q.before,?_,?_⟩
  · rw [remaining,beginAt,fastTime,mul_div_cancel₀ _ P.param.1.ne',slowTime]
    exact le_of_eq (by ring)
  · rw [joinAt,beginAt,fast_span _ P.param.1]
    linarith only [hp.2,hδ.1,hA]
  intro x hx
  obtain ⟨s,hs,rfl⟩ := fast_interval P.z' P.param.1 h₂ hx
  exact (hb s hs).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (add_pos h₅ h₄).le) (eta_positive P.param.1).le)

end FoldExit.Crossing
