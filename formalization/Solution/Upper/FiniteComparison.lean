module

public import Solution.Upper.AffineComparison

public section

/-! # Both joint errors from the coefficient at the moving exit -/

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

theorem Context.compare (F : Context h) (hi : I.idx = some d)
    (hr : r ≤ min B.r b) (hd : δ ≤ min B.δ b)
    (he : E' ≤ E) (W : System p ⟨B.b,B.ρ,r,δ⟩ m E' f) :
    comparison p ⟨B.b,B.ρ,r,δ⟩ E' := by
  let D : Box := ⟨B.b,B.ρ,r,δ⟩
  have hx : index p D = some d := F.idx.trans hi
  have hp : Entry.RegularPoint p D.b := F.reg
  refine ⟨hp.affine,m,standardAiry,f,W.realized,standardAiry_ok,W.asymptotic,W.correction,?_⟩
  change match index p D with
    | some i => finiteBounds p D m standardAiry f E' i
    | none => exceptional p D m standardAiry f E'
  rw [hx]
  obtain ⟨L,_,hl⟩ := finite_leading h F.box.path F.op hi hr hd W.asymptotic
  obtain ⟨K,_,hk⟩ := W.correction
  exact Estimate.finite_bounds h.hh hx (he.trans F.unit.le) W.asymptotic hl hk

lemma Context.from_selected (F : Context h) (hi : I.idx = some d)
    (hs : ∀ f : ℕ → Input → Exit, (∀ n, ∀ x ∈ ball p B, selected ip B m n x (f n x)) →
      ∀ E' ∈ Ioc 0 E, expansion p B m standardAiry f E' →
      ∃ a > (0:ℝ), ∀ r ≤ min B.r a, ∀ δ ≤ min B.δ a, thirdRate p ⟨B.b,B.ρ,r,δ⟩ f) :
    ∃ E' ∈ Ioc 0 E, ∃ a > (0:ℝ), ∀ r ≤ min B.r a, ∀ δ ≤ min B.δ a,
      comparison p ⟨B.b,B.ρ,r,δ⟩ E' := by
  obtain ⟨E',he,f,hf,hu⟩ := F.box.full h.hh F.space F.op
  obtain ⟨a,ha,hs'⟩ := hs f hf E' he (hu _ le_rfl _ le_rfl).2.2.2
  refine ⟨E',he,min a b,lt_min ha h.near.pos,?_⟩
  intro r hr δ hd
  obtain ⟨hw,_,_,ht⟩ := hu r (le_min_iff.mp hr).1 δ (le_min_iff.mp hd).1
  exact F.compare hi (hr.trans (min_le_min le_rfl (min_le_right _ _)))
    (hd.trans (min_le_min le_rfl (min_le_right _ _))) he.2
    ⟨hw,ht,hs' _ (hr.trans (min_le_min le_rfl (min_le_left _ _))) _
      (hd.trans (min_le_min le_rfl (min_le_left _ _)))⟩

end FoldExit.Upper
