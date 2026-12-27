module

public import Solution.Incoming.DefectPowers

@[expose] public section

/-! # Simultaneous smallness conditions on the outer interval -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {b ρ e a θ : ℝ}
    {J : LagRates} {A : OperatorWindow ip}

def trackingSize (S : StripData ip D b) (J : LagRates) (ρ : ℝ) :=
  trackBound S (lagConstants ip D J S.hI.le S.hY.le) ρ

def commonSize (S : StripData ip D b) (J : LagRates) (ρ : ℝ) :=
  outerSize b (trackingSize S J ρ)

lemma commonSize_pos (S : StripData ip D b) (J : LagRates) (ρ : ℝ) :
    0 < commonSize S J ρ := outerSize_pos b (trackBound_pos S _ ρ).le

structure OuterRange (S : StripData ip D b) (J : LagRates) (ρ : ℝ)
    (A : OperatorWindow ip) (e a : ℝ) : Prop extends OuterScale e a where
  eps_lt : e < A.E
  eps_inc : e < ip.R_inc
  initial : a^3 + a^2 ≤ 3*b/4
  overlap : trackingCut S J ρ * a^6 ≤ 1
  segment : ∃ δ, SegmentRadius D δ ∧ commonSize S J ρ * a^8 ≤ δ/2

lemma outer_range (S : StripData ip D b) (J : LagRates) (ρ : ℝ)
    (A : OperatorWindow ip) (hb : 0 < b) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), OuterRange S J ρ A e (cutoffUnit e) := by
  obtain ⟨δ,hd⟩ := segment_radius D
  have ht := cutoffUnit_zero
  have h₁ : Tendsto (fun e => cutoffUnit e^3 + cutoffUnit e^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.pow 3).add (ht.pow 2)
  have h₂ : Tendsto (fun e => trackingCut S J ρ * cutoffUnit e^6) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.pow 6).const_mul (trackingCut S J ρ)
  have h₃ : Tendsto (fun e => commonSize S J ρ * cutoffUnit e^8) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.pow 8).const_mul (commonSize S J ρ)
  filter_upwards [outer_scale,Ioo_mem_nhdsGT A.hE,Ioo_mem_nhdsGT ip.hR_inc_pos,
    h₁.eventually (gt_mem_nhds (by positivity : 0 < 3*b/4)),
    h₂.eventually (gt_mem_nhds one_pos),h₃.eventually (gt_mem_nhds (half_pos hd.pos))]
    with e he hE hR h₄ h₅ h₆
  exact ⟨he,hE.2,hR.2,le_of_lt h₄,le_of_lt h₅,δ,hd,le_of_lt h₆⟩

end FoldExit.Incoming
