module

public import Solution.Incoming.Entrance
public import Solution.PDE.Uniqueness

public section

/-! # The conserved slow mean orders the three exit discrepancies -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Observation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {B : Box} {n k j d : ℕ} {m : Family} {r r' : Run} {x y : Input}
    {u v w : X} {a b c C e E s t δ R : ℝ} {o : Obs}

lemma realized (h : realizes p B m E) (hx : x ∈ ball p B) (he : e ∈ Ioo 0 E) (n : ℕ) :
    first p B n e x (m.run n e x) := by
  obtain ⟨_,_,_,_,_,h⟩ := h
  exact (h n).2.2.2 x hx e he

lemma exit_identity (h : first p B n e x r) (he : 0 ≤ e) :
    avg (r.exit e).2.1 = avg (down p x.2)-(r.exit e).1 := by
  obtain ⟨ht,_,_,_,hT,_,_,hv⟩ := h
  exact (avg_v_eq he hv ⟨ht.le,hT.le⟩).trans (congrArg (· - e*r.t) (avg_project _ _))

lemma mean_le (v : X) : |avg v| ≤ ‖v‖ := lp.norm_apply_le_norm (by simp) v 0

lemma time_le_slow (h : first p B n e x r) (h' : first p B k e x r') (he : 0 ≤ e) :
    |(r.exit e-r'.exit e).1| ≤ ‖(r.exit e-r'.exit e).2.1‖ := by
  have hm : avgCLM ((r.exit e).2.1-(r'.exit e).2.1) = (r'.exit e).1-(r.exit e).1 := by
    rw [map_sub]
    change avg _-avg _ = _
    rw [exit_identity h he,exit_identity h' he,sub_sub_sub_cancel_left]
  have hl := mean_le ((r.exit e-r'.exit e).2.1)
  rw [show avg (r.exit e-r'.exit e).2.1 = _ from hm,abs_sub_comm] at hl
  exact hl

lemma exit_order (h : realizes p B m E) (hx : x ∈ ball p B) (he : e ∈ Ioo 0 E) (n : ℕ) :
    discrepancy p n m .time e x ≤ discrepancy p n m .slowField e x ∧
    discrepancy p n m .slowField e x ≤ discrepancy p n m .triple e x := by
  refine ⟨time_le_slow (realized h hx he n) (realized h hx he 0) he.1.le,?_⟩
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))

end FoldExit.Observation
