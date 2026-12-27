module

public import Solution.Analytic.FieldMonomials

public section

/-! # Power series coefficients evaluated on the two spatial fields -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
variable {p : Model} {n k j l : ℕ} {r t s a b c R M A C L K : ℝ} {u v w y : X}
variable {P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ}

lemma decompose (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ)
    (n : ℕ) (p : Model) (u v : X) (x : ℝ) :
    P n (fun _ => (value p u x,value p v x)) =
      ∑ f : Fin n → Bool, P n (fun i => axis (f i)) * ∏ i, value p (along u v (f i)) x := by
  rw [← axes p u v x,(P n).map_sum (fun (_ : Fin n) (b : Bool) => value p (along u v b) x • axis b)]
  apply Finset.sum_congr rfl
  intro f _
  rw [(P n).map_smul_univ (fun i => value p (along u v (f i)) x) (fun i => axis (f i)),
    smul_eq_mul,mul_comm]

lemma term_bound (P : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ) (n : ℕ)
    (hL : 0 < p.L) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hu : ‖boost r t u‖ ≤ A) (hv : ‖boost r t v‖ ≤ A) :
    ∃ w : X, (∀ x, value p w x = P n (fun _ => (value p u x,value p v x))) ∧
      ‖boost r t w‖ ≤ ‖P n‖ * (2*(Dual.cost p 0*A))^n := by
  have hm (f : Fin n → Bool) := monomial hL hr ht (fun i => along u v (f i))
    (A := A) (fun i => by unfold along; split; exact hu; exact hv) Finset.univ
  choose w hw hb using hm
  let c := fun f : Fin n → Bool => P n (fun i => axis (f i))
  refine ⟨∑ f, c f • w f,fun x => ?_,?_⟩
  · change evalAt p hL x _ = _
    rw [decompose P,map_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [map_smul,smul_eq_mul]
    exact congrArg (c f * ·) (hw f x)
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hp (f : Fin n → Bool) : ‖c f‖ ≤ ‖P n‖ := by
    simpa [axis_one] using (P n).le_opNorm (fun i => axis (f i))
  have hs (f : Fin n → Bool) : ‖boost r t (c f • w f)‖ ≤ ‖P n‖*(Dual.cost p 0*A)^n := by
    rw [map_smul,norm_smul]
    exact mul_le_mul (hp f) (by simpa using hb f) (norm_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum fun f _ => hs f).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  ring

end FoldExit.Analytic
