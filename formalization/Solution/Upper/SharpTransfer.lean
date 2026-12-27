module

public import Solution.Upper.CommonCutoff
public import Solution.Estimate.SharpFamily

public section

/-! # Transferring separation of local input pairs to both observation theorems -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Upper
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.AiryAsymp
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError FoldExit.Transport
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T e σ L c r δ : ℝ} {x : Input} {U : Set Input}
  {i j n N l d : ℕ} {h : Setup ip B m E b θ I} {P : Paths h l e σ}
  {G₀ : SpatialWindow ip} {H : OperatorWindow ip} {f : ℕ → Input → Exit} {A₀ : Airy}

theorem FiniteWindow.transfer (W : FiniteWindow h d E' C N f) (F : Context h)
    (ha : admissible p) (hi : I.idx = some d)
    (hr : r ∈ Ioc 0 (min B.r b)) (hd : δ ∈ Ioc 0 (min B.δ b))
    (hp : Accuracy.localPairs p ⟨B.b,B.ρ,r,δ⟩ m d) :
    let B' : Box := ⟨B.b,B.ρ,r,δ⟩
    realizes p B' m E' ∧ sharp p B' m E' d ∧ targets p B' m d := by
  intro B'
  have hr' := (le_min_iff.mp hr.2).1
  have hd' := (le_min_iff.mp hd.2).1
  obtain ⟨hu,hx⟩ := W.family r hr' δ hd'
  have hw := h.H.restrict hr' hd' W.cut
  obtain ⟨M,hM⟩ := h.W.region.wave
  obtain ⟨s,hs,N',hN',hl⟩ := Wave.independent_lower h.hh hM hw hu hr.1 hd.1.le
    (W.cut.2.trans h.heR) (W.cut.2.trans F.unit.le) hp
  have hc : Accuracy.continuousClock p B' m :=
    Accuracy.passage_time_continuous (restrictBox F.box hr' hd' W.cut) h.hh F.space F.op
  have hb : sharp p B' m E' d := by
    refine Estimate.sharp_from_bounds ha hr.1 hd.1 h.H.hρ hu hx
      (fun e he n x hy => W.rise e he n x (subball hr' hd' hy)) hs W.pos
      (W.first.trans_le (le_max_left N N')) ?_
    intro n hn e he
    obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
    have ho (x : Input) (hy : x ∈ ball p B') := W.rates e he n hn₁ x
      (subball (B := ⟨B.b,B.ρ,min B.r b,min B.δ b⟩) hr.2 hd.2 hy)
    exact ⟨hl n hn₂ e he,fun x hy => (ho x hy).exit,fun j hj x hy => (ho x hy).path j hj⟩
  exact ⟨hu,hb,Accuracy.targets_from_tests ha hr.1 hd.1 h.H.hρ hu hc hb
    (compact_upper h F.box F.space F.op hi hr.2 hd.2) hp⟩

end FoldExit.Upper
