module

public import Solution.Observation.ExitOrder

@[expose] public section

/-! # Dependence of the Galerkin observation on exactly the two projected fields -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Observation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {B : Box} {n k j d : ℕ} {m : Family} {r r' : Run} {x y : Input}
    {u v w : X} {a b c C e E s t δ R : ℝ} {o : Obs}

def data (p : Model) (n : ℕ) (x : Input) : X × X :=
  (proj n (down p x.1),proj n (down p x.2))

lemma first_congr (h : first p B n e x r) (hd : data p n x = data p n y) :
    first p B n e y r := by
  obtain ⟨hu,hv⟩ := Prod.mk.inj hd
  unfold first at *
  rw [← hu,← hv]
  exact h

lemma same_prediction (hL : 0 < p.L) (h : realizes p B m E)
    (he : e ∈ Ioo 0 E) (hx : x ∈ ball p B) (hy : y ∈ ball p B)
    (hd : data p n x = data p n y) :
    actual n m e x = actual n m e y :=
  run_unique_exit hL he.1 (first_congr (realized h hx he n) hd) (realized h hy he n)

theorem galerkin_rule (hL : 0 < p.L) (h : realizes p B m E)
    (he : e ∈ Ioo 0 E) (n : ℕ) :
    ∃ rule, ∀ x ∈ ball p B, loss p n m e rule x = discrepancy p n m .time e x := by
  classical
  let R (u v : X) := ∃ x ∈ ball p B, data p n x = (u,v)
  let rule (u v : X) : ℝ :=
    if h : R u v then (actual n m e h.choose).1 else 0
  refine ⟨rule,?_⟩
  intro x hx
  have hr : R (data p n x).1 (data p n x).2 := ⟨x,hx,rfl⟩
  have hu : rule (data p n x).1 (data p n x).2 = (actual n m e x).1 := by
    rw [show rule _ _ = _ from dite_eq_left hr]
    exact congrArg Prod.fst (same_prediction hL h he hr.choose_spec.1 hx hr.choose_spec.2)
  change |rule (data p n x).1 (data p n x).2-(actual 0 m e x).1| = _
  rw [hu]
  rfl

end FoldExit.Observation
