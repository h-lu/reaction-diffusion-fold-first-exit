module

public import Solution.Memory.QuadraticPDE

@[expose] public section

/-! # A normalized first mode and its preimage in every entrance space -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Memory
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ} {g : Chart}
    {z : Contact} {x x' : Input} {u u' : Exit} {v w w' : X} {E : ℝ} {F₀ : PassageBox ip B m E}
variable {a b s t r T d c K L M δ ε : ℝ} {y y' W W' : ℝ → X} {ξ ξ' h i : X}
    {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ} {A : OperatorWindow ip}

def first : X := lp.single 2 1 (1:ℝ)

lemma first_apply (j : ℕ) : first j = if j = 1 then 1 else 0 := by
  by_cases hj : j = 1
  · subst j
    simp [first]
  simp [first,hj]

lemma first_norm : ‖first‖ = 1 := by rw [first,lp.norm_single (by norm_num),norm_one]
lemma first_avg : avg first = 0 := by simp [avg,first_apply]
lemma first_Q : Q first = first := by rw [FoldExit.Q,first_avg,flat_zero,sub_zero]

lemma first_heat (p : Model) (ht : 0 ≤ t) :
    heat p t first = Real.exp (-μ p 1*t) • first := by
  ext j
  rw [heat_apply p t ht,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,first_apply]
  split <;> simp_all

def upFirst (p : Model) : X := (q p 1 ^ (((p.h : ℝ)-1)/2)) • first

lemma down_first (hh : 1 ≤ p.h) : down p (upFirst p) = first := by
  rw [← downCLM_eq_down hh,upFirst]
  ext j
  unfold downCLM
  rw [diagCLM_apply, lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,first_apply]
  split
  · subst j
    rw [mul_one,inv_mul_cancel₀ (Real.rpow_pos_of_pos (q_pos p 1) _).ne']
  simp

def inputMode (p : Model) (a t : ℝ) := flat a + t • upFirst p

lemma mode_down (hh : 1 ≤ p.h) (a t : ℝ) : down p (inputMode p a t) = flat a + t • first := by
  rw [inputMode,← downCLM_eq_down hh,map_add,map_smul,downCLM_eq_down,
    downCLM_eq_down,down_flat hh,down_first hh]

lemma mode_avg (p : Model) (a t : ℝ) : avg (inputMode p a t) = a := by
  rw [inputMode,upFirst,avg,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,
    lp.coeFn_smul,Pi.smul_apply,first_apply,flat_apply]
  simp

lemma mode_dist (p : Model) (a : ℝ) (ht : 0 ≤ t) :
    ‖inputMode p a t-flat a‖ = t*‖upFirst p‖ := by
  rw [inputMode,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]

end FoldExit.Memory
