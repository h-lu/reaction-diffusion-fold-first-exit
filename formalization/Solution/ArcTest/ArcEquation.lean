module

public import Solution.ArcTest.PrimitiveMaximum

@[expose] public section

/-! # Testing a differentiated source on a monotone cosine interval -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.ArcTest

set_option autoImplicit false

variable {f g u v y z A V H D M P F G : ℝ → ℝ}
  {s t x a b c d k l r ε δ α β σ η : ℝ}

open Real

structure Experiment (F : ℝ → ℝ) (s : ℝ) where
  A : ℝ → ℝ
  Y : ℝ → ℝ
  V : ℝ → ℝ
  approx : close A
  center : ContinuousAt A 0
  field : ContinuousOn Y (Ioc 0 stop)
  velocity : ContinuousOn V (Ioc 0 stop)
  start : Tendsto V (𝓝[>] 0) (𝓝 0)
  final : Y stop = 0
  stopped : V stop = 0
  deriv : ∀ x ∈ Ioo 0 stop, HasDerivAt Y (V x) x
  equation : ∀ x ∈ Ioo 0 stop, ∃ k ∈ Icc (0:ℝ) (1/16),
    HasDerivAt V (k*Y x + A x*F (s*cos x)) x

def drop (H : ℝ → ℝ) (s x : ℝ) := 1 - H (s*cos x) / H s

lemma drop_deriv (hd : HasDerivAt H (F (s*cos x)) (s*cos x)) :
    HasDerivAt (drop H s) (s/H s * F (s*cos x) * sin x) x := by
  have hh := (((hd.comp x ((hasDerivAt_cos x).const_mul s)).div_const (H s)).const_sub 1)
  convert hh using 1
  · rfl
  ring

lemma peak.impossible (hh : peak H s) (h₀ : H 0 = 0)
    (hd : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt H (F (s*r)) (s*r)) (e : Experiment F s) : False := by
  have hD (x : ℝ) (hx : x ∈ Icc 0 stop) := drop_deriv (hd _ (cos_range hx))
  have he := hD 0 (left_mem_Icc.mpr stop_pos.le)
  rw [sin_zero,mul_zero] at he
  have hv := e.start.const_mul (s/H s)
  rw [mul_zero] at hv
  refine corrected_impossible (V:=fun x => s/H s * e.V x) (D:=drop H s)
    (y:=fun x => s/H s * e.Y x) e.approx e.center
    (continuousOn_const.mul e.field) (continuousOn_const.mul e.velocity)
    (fun x hx => (hD x (Ioc_subset_Icc_self hx)).continuousAt.continuousWithinAt)
    hv he ?_ ?_ ?_ ?_ ?_
  · rw [drop,cos_zero,mul_one,div_self hh.1,sub_self]
  · rw [drop,stop,cos_pi_div_two,mul_zero,h₀,zero_div,sub_zero]
  · rw [e.stopped,mul_zero]
  · rw [e.final,mul_zero]
  intro x hx
  obtain ⟨k,hk,hk'⟩ := e.equation x hx
  have hx' := Ioo_subset_Icc_self hx
  refine ⟨sub_le_sub_left (hh.2 _ (cos_range hx')) _,(e.deriv x hx).const_mul _,
    k,hk,_,hD x hx',?_⟩
  have hs := sin_pos (Ioo_subset_Ioc_self hx)
  convert hk'.const_mul (s/H s) using 1
  unfold quotient
  field_simp

end FoldExit.ArcTest
