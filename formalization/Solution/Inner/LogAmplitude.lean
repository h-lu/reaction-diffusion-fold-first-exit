module

public import Solution.Inner.ClockLimit

@[expose] public section

/-! # Uniform bound for the logarithm in the outgoing slow constant -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}
variable {x y z v P D N A T : ℝ}

def normCost (K C D : ℝ) := 1+2*|Real.log D|+C+(K+4)

lemma JetRange.normalization (h : JetRange K C L D) (hd : 0 < D) (u : q.bounded K)
    (p : PoleControl q C) : |Real.log (q.normalization/q.k)| ≤ normCost K C D := by
  let s := q.pole-D
  have he : q.pole-s = D := by unfold s; ring
  have hs : q.pole-s ∈ Ioc 0 D := by rw [he]; exact ⟨hd,le_rfl⟩
  have j := h q u p s hs
  have hv := (p.values s j.span).2.2.2
  have hf := j.field.trans j.half
  rw [he] at hv hf
  have ha : |Real.log q.normalization| ≤ 1+2*|Real.log D|+C := by
    rw [abs_le] at hv hf ⊢
    constructor <;> linarith only [hv.1,hv.2,hf.1,hf.2,le_abs_self (Real.log D),neg_le_abs (Real.log D)]
  rw [Real.log_div (norm_ai_pos u).ne' u.kpos.ne']
  exact (abs_sub _ _).trans (add_le_add ha (log_fold u))

end FoldExit.Inner
