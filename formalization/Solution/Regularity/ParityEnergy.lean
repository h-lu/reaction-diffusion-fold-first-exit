module

public import Solution.Regularity.Reflection

@[expose] public section

/-! # Integration by parts switching between cosine and sine coordinates -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Regularity
open FoldExit.Spectral

open MeasureTheory
variable {p : Model} {f g u v : ℝ → ℝ} {w y : X} {D A B C M R K L t s : ℝ}
    {k i j n N : ℕ} {b : Bool}
variable {r : Reaction} {e : ℝ}

def basis (p : Model) (b : Bool) (j : ℕ) := if b then sinMode p j else mode p j

def freq (p : Model) (b : Bool) (j : ℕ) :=
  if b then (j:ℝ) * Real.pi / p.L else -((j:ℝ) * Real.pi / p.L)

def component (p : Model) (b : Bool) (f : ℝ → ℝ) (j : ℕ) :=
  (∫ x in -(p.L/2)..p.L/2, f x * basis p b j x) / p.L

lemma freq_sq (p : Model) (b : Bool) (j : ℕ) : freq p b j ^ 2 = μ p j := by
  cases b <;> simp [freq,μ]

lemma basis_deriv (p : Model) (b : Bool) (j : ℕ) (x : ℝ) :
    HasDerivAt (basis p b j) (freq p b j * basis p (!b) j x) x := by
  cases b
  · exact hasDerivAt_mode p j x
  exact hasDerivAt_sinMode p j x

lemma basis_cont (p : Model) (b : Bool) (j : ℕ) : Continuous (basis p b j) :=
  continuous_iff_continuousAt.mpr fun x => (basis_deriv p b j x).continuousAt

lemma basis_bound (p : Model) (b : Bool) (j : ℕ) (x : ℝ) : |basis p b j x| ≤ Real.sqrt 2 := by
  cases b
  · exact mode_abs_le p j x
  exact sinMode_abs_le p j x

lemma boundary_zero (hL : 0 < p.L) (h : parity p b f) (j : ℕ) :
    f (p.L/2) * basis p (!b) j (p.L/2) - f (-(p.L/2)) * basis p (!b) j (-(p.L/2)) = 0 := by
  cases b
  · simp [basis,sinMode_right_bdry hL,sinMode_left_bdry]
  simp [h.1.zero,h.2.zero]

lemma derivative_sq (hL : 0 < p.L) (h : parity p b f)
    (hf : Differentiable ℝ f) (hc : Continuous (deriv f)) (j : ℕ) :
    component p (!b) (deriv f) j ^ 2 = μ p j * component p b f j ^ 2 := by
  have hd (x : ℝ) : HasDerivAt (basis p (!b) j) (freq p (!b) j * basis p b j x) x := by
    simpa using basis_deriv p (!b) j x
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -(p.L/2)) (b := p.L/2) (fun x _ => (hd x)) (fun x _ => (hf x).hasDerivAt)
    ((continuous_const.mul (basis_cont p b j)).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  simp only [mul_comm (basis p (!b) j _) _,mul_right_comm (freq p (!b) j) _ _] at hi
  rw [boundary_zero hL h j,zero_sub] at hi
  have hh : (fun x => freq p (!b) j * f x * basis p b j x) =
      fun x => freq p (!b) j * (f x * basis p b j x) := funext fun _ => mul_assoc _ _ _
  rw [hh,intervalIntegral.integral_const_mul] at hi
  rw [component,component,hi,neg_div,neg_sq,mul_div_assoc,mul_pow,freq_sq]

lemma parseval (hL : 0 < p.L) (b : Bool) (hf : Continuous f) :
    Summable (fun j => component p b f j ^ 2) ∧
      ∑' j, component p b f j ^ 2 = energy p f := by
  cases b
  · exact cosine_parseval hL (memLp_of_continuousOn_Ioc hf.continuousOn)
  exact sine_parseval hL (memLp_of_continuousOn_Ioc hf.continuousOn)

end FoldExit.Regularity
