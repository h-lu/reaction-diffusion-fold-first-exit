module

public import Solution.Analytic.EvenMajorant

@[expose] public section

/-! # Finite products of fields in the weighted norm -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
variable {p : Model} {n k j l : ℕ} {r t s a b c R M A C L K : ℝ} {u v w y : X}

def evalAt (p : Model) (hL : 0 < p.L) (x : ℝ) : X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => value p u x
      map_add' := fun u v => value_add hL u v x
      map_smul' := fun c u => value_smul p c u x }
    (Real.sqrt 2 * Real.sqrt (∑' j, (q p j)⁻¹)) fun u => by
      change ‖value p u x‖ ≤ _
      rw [Real.norm_eq_abs]
      exact value_abs_le hL _ _

lemma boost_flat (r : ℝ) (ht : 0 ≤ t) (a : ℝ) : boost r t (flat a) = flat a := by
  ext j
  by_cases hj : j = 0
  · subst j; simp [boost_at,weight,min_eq_left ht]
  simp [boost_at,flat_apply,hj]

lemma monomial {ι : Type} (hL : 0 < p.L) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (f : ι → X) (hb : ∀ i, ‖boost r t (f i)‖ ≤ A) (s : Finset ι) :
    ∃ w : X, (∀ x, value p w x = ∏ i ∈ s, value p (f i) x) ∧
      ‖boost r t w‖ ≤ (Dual.cost p 0*A)^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨flat 1,fun x => by rw [Spectral.value_flat,Finset.prod_empty],?_⟩
    rw [boost_flat r ht,Spectral.norm_flat,abs_one,Finset.card_empty,pow_zero]
  | @insert i s hi ih =>
    obtain ⟨w,hw,h⟩ := ih
    have hA := (norm_nonneg _).trans (hb i)
    have hp := Dual.cost_pos p 0
    refine ⟨specMul p (f i) w,fun x => ?_,?_⟩
    · rw [value_specMul hL,hw,Finset.prod_insert hi]
    rw [Finset.card_insert_of_notMem hi,pow_succ']
    exact (boost_mul hL hr ht (f i) w).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hb i) hp.le) h (norm_nonneg _) (by positivity))

def axis (b : Bool) : ℝ × ℝ := if b then (1,0) else (0,1)
def along (u v : X) (b : Bool) := if b then u else v

lemma axis_one (b : Bool) : ‖axis b‖ = 1 := by
  cases b <;> simp [axis,Prod.norm_def]

lemma axes (p : Model) (u v : X) (x : ℝ) :
    (∑ i : Bool, value p (along u v i) x • axis i) = (value p u x,value p v x) := by
  simp [along,axis,Prod.smul_mk,Prod.mk_add_mk]

end FoldExit.Analytic
