module

public import Solution.Transport.ProfileBox

@[expose] public section

/-! # Simultaneous comparison on an interval with previously controlled history -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Transport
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
variable {P : Paths h l e σ}
variable {α β : ℝ → ℝ} {Z : ℝ} {c : Control h l H}

structure Barrier (c : Control h l H) (C : ℝ) (P : Paths h l e σ)
    (s t : ℝ) (α β : ℝ → ℝ) : Prop where
  left : θ/e ≤ s
  order : s ≤ t
  right : t ≤ P.stop
  prev : history P s (c.width*α s)
  start : |da P s| < α s ∧ ‖dv P s‖ < β s ∧ ‖du P s‖ < c.width*α s
  inc : MonotoneOn α (Icc s t)
  size : ∀ x ∈ Icc s t, SizeConditions c e σ (α x) (β x)
  slow : ∀ x ∈ Icc s t, ∃ d, HasDerivAt β d x ∧ e*(c.slowCost*α x) < d
  mean : ∀ x ∈ Icc s t, ∃ d, HasDerivAt α d x ∧
    tangent P x*α x + c.meanCost C*β x < d

lemma Barrier.history_at (q : Barrier c C P s t α β) (hx : T ∈ Icc s t)
    (hd : ∀ y ∈ Icc s T, ‖dv P y‖ ≤ β y ∧ ‖du P y‖ ≤ c.width*α y) :
    history P T (c.width*α T) := by
  intro y hy
  have hi := (mul_le_mul_of_nonneg_left
    (q.inc (left_mem_Icc.mpr q.order) hx hx.1) c.width_pos.le)
  rcases le_total y s with hh|hh
  · exact (q.prev y ⟨hy.1,hh⟩).mono hi
  have hy' : y ∈ Icc s t := ⟨hh,hy.2.trans hx.2⟩
  have hb := hd y ⟨hh,hy.2⟩
  exact (field_dist.mpr ⟨hb.2,hb.1.trans ((q.size y hy').major P.pos)⟩).mono
    (mul_le_mul_of_nonneg_left (q.inc hy' hx hy.2) c.width_pos.le)

lemma Barrier.improve (q : Barrier c C P s t α β) (j : VelocityBounds ip.rp.fc C)
    (g : Ready P H) (hx : T ∈ Ioc s t)
    (hp : ∀ y ∈ Ico s T, |da P y| < α y ∧ ‖dv P y‖ < β y ∧ ‖du P y‖ < c.width*α y)
    (hu : |da P T| ≤ α T) (hv : ‖dv P T‖ ≤ β T) (hw : ‖du P T‖ ≤ c.width*α T) :
    |da P T| < α T ∧ ‖dv P T‖ < β T ∧ ‖du P T‖ < c.width*α T := by
  have ht := Ioc_subset_Icc_self hx
  have hi : T ∈ Icc (θ/e) P.stop := ⟨q.left.trans hx.1.le,hx.2.trans q.right⟩
  have hh := q.history_at ht (by
    intro y hy
    rcases hy.2.eq_or_lt with h|h
    · subst y
      exact ⟨hv,hw⟩
    exact ⟨(hp y ⟨hy.1,h⟩).2.1.le,(hp y ⟨hy.1,h⟩).2.2.le⟩)
  have ha := (norm_nonneg _).trans hw
  have sz := q.size T ht
  obtain ⟨d,hd,hb⟩ := c.mean_rate j g hi ha hh
  obtain ⟨a,hα,hα'⟩ := q.mean T ht
  obtain ⟨v,hv',hv''⟩ := c.slow_rate g hi ha hh
  obtain ⟨b,hβ,hβ'⟩ := q.slow T ht
  refine ⟨scalar_test hx.1 hd hα (fun y hy => (hp y hy).1) hu
      (M := c.meanCost C*β T) (a₀ := tangent P T) ?_ hα',
    vector_test hx.1 hv' hβ (P.pos.trans_le sz.floor) (fun y hy => (hp y hy).2.1) hv ?_,
    (c.reconstruct g hi ha hh).trans_lt ?_⟩
  · exact hb.trans ((add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add hv (pow_le_pow_left₀ (abs_nonneg _) hu 2)) (zero_le_one.trans j.one))
      le_rfl).trans (sz.mean j))
  · exact hv''.trans_lt ((mul_le_mul_of_nonneg_left sz.slow P.param.1.le).trans_lt hβ')
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hu hv)
    (zero_le_one.trans c.surface.one))).trans_lt (sz.fast P.pos)

end FoldExit.Transport
