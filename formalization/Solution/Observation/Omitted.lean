module

public import Solution.Observation.Synchronous
import all Mathlib.Basic.Real.Basic

public section

/-! # The first omitted coordinate and the sharp initial tail -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Observation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {B : Box} {n k j d : ℕ} {m : Family} {r r' : Run} {x y : Input}
    {u v w : X} {a b c C e E s t δ R : ℝ} {o : Obs}

lemma down_mode (hh : 1 ≤ p.h) (u : X) (n : ℕ) :
    down p u n = tail p n 1 * u n := by
  rw [← downCLM_eq_down hh,downCLM,diagCLM_apply,tail,Nat.cast_one,
    show ((1:ℝ)-p.h)/2 = -(((p.h:ℝ)-1)/2) by ring,Real.rpow_neg (q_pos p n).le]

lemma down_coef (hh : 1 ≤ p.h) (u : X) (n : ℕ) :
    coef p (down p u) n = tail p n 0 * u n := by
  rw [coef,down_mode hh,tail,tail,Real.sqrt_eq_rpow,div_eq_mul_inv, mul_right_comm,
    ← Real.rpow_neg (q_pos p n).le,← Real.rpow_add (q_pos p n)]
  congr 2
  push_cast
  ring

lemma omitted_mode (hh : 1 ≤ p.h) (hn : 0 < n) (hj : j ≤ 1) (u : X) :
    tail p n j * |u n| ≤ spatial p j (proj n (down p u)-down p u) := by
  have h : (proj n (down p u)-down p u) n = -down p u n := by
    simp [proj_apply,hn.ne']
  interval_cases j
  · rw [← coefficients_norm]
    refine le_trans (b:=|(coefficients p (proj n (down p u)-down p u)) n|) ?_
      (lp.norm_apply_le_norm (by simp) _ n)
    rw [coefficients_apply,coef,h,neg_div,abs_neg,← coef,down_coef hh,abs_mul,
      abs_of_pos (show 0 < tail p n 0 from q_rpow_pos _ _ _)]
  change _ ≤ ‖proj n (down p u)-down p u‖
  refine le_trans (b:=|(proj n (down p u)-down p u) n|) ?_ (lp.norm_apply_le_norm (by simp) _ n)
  rw [h,abs_neg,down_mode hh,abs_mul,abs_of_pos (show 0 < tail p n 1 from q_rpow_pos _ _ _)]

lemma sync_coordinate (hh : 1 ≤ p.h) (h : realizes p B m E) (hx : x ∈ ball p B)
    (he : e ∈ Ioo 0 E) (hn : 0 < n) (hj : j ≤ 1) :
    tail p n j * |x.1 n| ≤ sync p n m j e x :=
  (omitted_mode hh hn hj _).trans (sync_initial h hx he _ _)

lemma sync_tail (hh : 1 ≤ p.h) (h : realizes p B m E) (he : e ∈ Ioo 0 E)
    (hr : 0 ≤ B.r) (hd : 0 ≤ B.δ) (hn : 0 < n) (hj : j ≤ 1) :
    ∃ x ∈ ball p B, B.r * tail p n j ≤ sync p n m j e x := by
  let x : Input := (flat (center p B.b) + lp.single 2 n B.r,flat B.b)
  have hx : x ∈ ball p B := by
    refine ⟨avg_flat _,?_,by simpa [x] using hd⟩
    simp [x,lp.norm_single (by norm_num : 0 < (2:ENNReal)),Real.norm_eq_abs,abs_of_nonneg hr]
  have hu : x.1 n = B.r := by simp [x,flat_apply,hn.ne']
  refine ⟨x,hx,?_⟩
  simpa only [hu,abs_of_nonneg hr,mul_comm] using sync_coordinate hh h hx he hn hj

end FoldExit.Observation
