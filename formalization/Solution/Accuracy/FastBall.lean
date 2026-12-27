module

public import Solution.Accuracy.Unbounded

@[expose] public section

/-! # An omitted fast coordinate in every smaller relative open set -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
variable {p : Model} {B : Box} {m : Family} {o : Obs} {d i j k n : ℕ}
    {C c E ε s t : ℝ} {a b e τ : ℕ → ℝ} {N : ℕ → ℕ}
    {f g : ℕ → Input → ℝ} {K : Set Input} {x : Input}
variable {U : Set ↥(ball p B)} {V : Set ↥U} {κ : ℕ → ℕ}

def interiorFast (p : Model) (B : Box) : Set ↥(ball p B) :=
  {x | ‖x.val.1-flat (center p B.b)‖ < B.r}

lemma fast_open (p : Model) (B : Box) : IsOpen (interiorFast p B) :=
  isOpen_lt ((continuous_subtype_val.fst.sub continuous_const).norm) continuous_const

lemma fast_nonempty (hr : 0 < B.r) (hd : 0 < B.δ) : (interiorFast p B).Nonempty := by
  let x : Input := (flat (center p B.b),flat B.b)
  have hx : x ∈ ball p B := ⟨avg_flat _,by simpa [x] using hr.le,by simpa [x] using hd.le⟩
  exact ⟨⟨x,hx⟩,by simpa [interiorFast,x] using hr⟩

lemma boost (n : ℕ) (x : Input) (hc : 0 < c) :
    ∃ y : Input, y.2 = x.2 ∧ dist y x = c ∧ c ≤ |y.1 n| := by
  let b : ℝ := if 0 ≤ x.1 n then c else -c
  have hb : |b| = c := by unfold b; split <;> simp [abs_of_pos hc]
  refine ⟨(x.1+lp.single 2 n b,x.2),rfl,?_,?_⟩
  · rw [Prod.dist_eq,dist_eq_norm,dist_self,add_sub_cancel_left,lp.norm_single (by norm_num),
      Real.norm_eq_abs,hb,max_eq_left hc.le]
  change c ≤ |(x.1+lp.single 2 n b : X) n|
  rw [lp.coeFn_add,Pi.add_apply,lp.single_apply_self]
  unfold b
  split
  · exact (by linarith : c ≤ x.1 n+c).trans (le_abs_self _)
  exact (by linarith : c ≤ -(x.1 n + -c)).trans (neg_le_abs _)

theorem fast_coordinate {V : Set ↥(interiorFast p B)} (ho : IsOpen V) (hn : V.Nonempty) :
    ∃ c > (0:ℝ), ∀ n : ℕ, ∃ y ∈ V, c ≤ |y.val.val.1 n| := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨δ,hδ,h⟩ := Metric.isOpen_iff.mp ho x hx
  have ht : ‖x.val.val.1-flat (center p B.b)‖ < B.r := x.property
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hδ (sub_pos.mpr ht))
  refine ⟨c,hc,?_⟩
  intro n
  obtain ⟨y,hy,hd,hm⟩ := boost n x.val.val hc
  have ht' : ‖y.1-flat (center p B.b)‖ < B.r := by
    have h₁ : ‖y.1-x.val.val.1‖ ≤ c := by rw [← hd,dist_eq_norm]; exact le_max_left _ _
    refine (norm_sub_le_norm_sub_add_norm_sub y.1 x.val.val.1 _).trans_lt ?_
    linarith only [h₁,(lt_min_iff.mp hc').2]
  have hb : y ∈ ball p B := ⟨hy ▸ x.val.property.1,ht'.le,by rw [hy]; exact x.val.property.2.2⟩
  exact ⟨⟨⟨y,hb⟩,ht'⟩,h (hd.trans_lt (lt_min_iff.mp hc').1),hm⟩

end FoldExit.Accuracy
