module

public import Solution.Regularity.JetAlgebra

public section

/-! # Multiplication at all derivative orders with a common scale -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Regularity
open FoldExit.Spectral

open MeasureTheory
variable {p : Model} {f g u v : ℝ → ℝ} {w y : X} {D A B C M R K L t s : ℝ}
    {k i j n N : ℕ} {b : Bool}

variable {P : (ℝ → ℝ) → ℝ → Prop}

lemma jet.add (h : AlgebraRule P) (hf : jet P k f A D) (hg : jet P k g B D) :
    jet P k (f+g) (2*(A+B)) D := by
  induction k generalizing A B f g with
  | zero =>
    exact jet.zero (mul_nonneg two_pos.le (add_nonneg hf.1 hg.1)) hf.2.1
      (hf.base.1.add hg.base.1) (h.add hf.base.1 hg.base.1 hf.1 hg.1 hf.base.2 hg.base.2)
  | succ k ih =>
    apply jet.step (mul_nonneg two_pos.le (add_nonneg hf.1 hg.1)) (hf.succ.1.add hg.succ.1)
      (h.add hf.base.1 hg.base.1 hf.1 hg.1 hf.base.2 hg.base.2)
    rw [show deriv (f+g) = deriv f + deriv g from funext fun x =>
      deriv_add (hf.succ.1 x) (hg.succ.1 x),mul_assoc,add_mul]
    exact ih hf.succ.2 hg.succ.2

lemma jet.mul (h : AlgebraRule P) (hf : SupJet k f A D) (hg : jet P k g B D) :
    jet P k (f*g) (4^k*A*B) D := by
  induction k generalizing A B f g with
  | zero =>
    rw [pow_zero,one_mul]
    exact jet.zero (mul_nonneg hf.1 hg.1) hf.2.1 (hf.base.1.mul hg.base.1)
      (h.mul hf.base.1 hg.base.1 hf.base.2 hg.base.2)
  | succ k ih =>
    have ha := hf.1
    have hb := hg.1
    have hn : 0 ≤ 4^(k+1)*A*B := by positivity
    have ht : A*B ≤ 4^(k+1)*A*B :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha (one_le_pow₀ (by norm_num))) hb
    apply jet.step hn (hf.succ.1.mul hg.succ.1)
      (h.mono (mul_nonneg ha hb) ht (h.mul hf.base.1 hg.base.1 hf.base.2 hg.base.2))
    have he : deriv (f*g) = deriv f * g + f * deriv g := funext fun x =>
      deriv_mul (hf.succ.1 x) (hg.succ.1 x)
    rw [he,show 4^(k+1)*A*B*D = 2*(4^k*(A*D)*B + 4^k*A*(B*D)) by ring]
    exact jet.add h (ih hf.succ.2 (hg.trim (Nat.le_succ _)))
      (ih (hf.trim (Nat.le_succ _)) hg.succ.2)

end FoldExit.Regularity
