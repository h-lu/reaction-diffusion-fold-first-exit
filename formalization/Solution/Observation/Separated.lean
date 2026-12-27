module

public import Solution.Observation.ExactProjection

@[expose] public section

/-! # Indistinguishable pairs force a time loss for every rule -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Observation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {B : Box} {n k j d : ℕ} {m : Family} {r r' : Run} {x y : Input}
    {u v w : X} {a b c C e E s t δ R : ℝ} {o : Obs}

def separated (p : Model) (n : ℕ) (m : Family) (e : ℝ) (K : Set Input) (s : ℝ) : Prop :=
  ∃ x ∈ K, ∃ y ∈ K, data p n x = data p n y ∧ s ≤ |(actual 0 m e x).1-(actual 0 m e y).1|

variable {K : Set Input}

lemma separated.loss (h : separated p n m e K s) (rule : X → X → ℝ) :
    ∃ x ∈ K, s/2 ≤ FoldExit.loss p n m e rule x := by
  obtain ⟨x,hx,y,hy,hd,hs⟩ := h
  have ht := hs.trans (abs_sub_le _ (rule (data p n x).1 (data p n x).2) _)
  rw [abs_sub_comm (actual 0 m e x).1,hd] at ht
  have ht' : s ≤ FoldExit.loss p n m e rule x + FoldExit.loss p n m e rule y := by
    unfold FoldExit.loss
    rw [(Prod.mk.inj hd).1,(Prod.mk.inj hd).2]
    exact ht
  by_cases h' : s/2 ≤ FoldExit.loss p n m e rule x
  · exact ⟨x,hx,h'⟩
  exact ⟨y,hy,by linarith only [h',ht']⟩

lemma separated.time (h : separated p n m e K s) (hL : 0 < p.L)
    (hu : realizes p B m E) (he : e ∈ Ioo 0 E) (hk : K ⊆ ball p B) :
    ∃ x ∈ K, s/2 ≤ discrepancy p n m .time e x := by
  obtain ⟨rule,hr⟩ := galerkin_rule hL hu he n
  obtain ⟨x,hx,hv⟩ := h.loss rule
  exact ⟨x,hx,hv.trans_eq (hr _ (hk hx))⟩

lemma separated.minimax (h : separated p n m e (ball p B) (c*s)) (hL : 0 < p.L)
    (hu : realizes p B m E) (he : e ∈ Ioo 0 E)
    (ha : ∀ x ∈ ball p B, discrepancy p n m .time e x ≤ C*s) :
    FoldExit.minimax p n B m e (c/2) C s := by
  obtain ⟨rule,hr⟩ := galerkin_rule hL hu he n
  refine ⟨fun rule' => ?_,rule,fun x hx => (hr _ hx).trans_le (ha _ hx)⟩
  rw [div_mul_eq_mul_div]
  exact h.loss rule'

end FoldExit.Observation
