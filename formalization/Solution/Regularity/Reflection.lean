module

public import Solution.Regularity.SpatialComposition

@[expose] public section

/-! # Even and odd reflections at both Neumann endpoints -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Regularity
open FoldExit.Spectral

open MeasureTheory
variable {p : Model} {f g u v : ℝ → ℝ} {w y : X} {D A B C M R K L t s : ℝ}
    {k i j n N : ℕ} {b : Bool}
variable {r : Reaction} {e : ℝ}

def reflected (b : Bool) (a : ℝ) (f : ℝ → ℝ) :=
  ∀ x, f (2*a-x) = if b then -f x else f x

def parity (p : Model) (b : Bool) (f : ℝ → ℝ) :=
  reflected b (-(p.L/2)) f ∧ reflected b (p.L/2) f

lemma reflected.zero {a : ℝ} (h : reflected true a f) : f a = 0 := by
  have he := h a
  rw [show 2*a-a=a by ring,ite_eq_left rfl] at he
  linarith only [he]

lemma reflected.derivative {a : ℝ} (h : reflected b a f) (hd : Differentiable ℝ f) :
    reflected (!b) a (deriv f) := by
  intro x
  have hh : HasDerivAt (fun t => f (2*a-t)) (deriv f (2*a-x)*(-1)) x :=
    (hd _).hasDerivAt.comp x ((hasDerivAt_id' x).const_sub (2*a))
  cases b
  · have he : (fun t => f (2*a-t)) = f := funext h
    rw [he] at hh
    have hs := hh.deriv
    simp only [Bool.not_false,↓reduceIte]
    linarith only [hs]
  have he : (fun t => f (2*a-t)) = (fun t => -f t) := funext h
  rw [he] at hh
  have hs := hh.unique (hd x).hasDerivAt.neg
  simp
  linarith only [hs]

lemma parity.derivative (h : parity p b f) (hd : Differentiable ℝ f) :
    parity p (!b) (deriv f) :=
  ⟨h.1.derivative hd,h.2.derivative hd⟩

lemma mode_even (hL : 0 < p.L) (j : ℕ) : parity p false (mode p j) := by
  by_cases hj : j = 0
  · subst j; simp [parity,reflected,mode_zero]
  constructor <;> intro x <;> simp only [mode,hj,Bool.false_eq_true,↓reduceIte]
  · rw [show (j:ℝ)*Real.pi*(2* -(p.L/2)-x+p.L/2)/p.L =
        -((j:ℝ)*Real.pi*(x+p.L/2)/p.L) by ring,Real.cos_neg]
  rw [show (j:ℝ)*Real.pi*(2*(p.L/2)-x+p.L/2)/p.L =
      -((j:ℝ)*Real.pi*(x+p.L/2)/p.L)+(j:ℝ)*(2*Real.pi) by field_simp; ring,
    Real.cos_add_nat_mul_two_pi,Real.cos_neg]

lemma value_even (hL : 0 < p.L) (w : X) : parity p false (value p w) := by
  constructor
  · intro x
    exact tsum_congr fun j => congrArg (coef p w j * ·) ((mode_even hL j).1 x)
  intro x
  exact tsum_congr fun j => congrArg (coef p w j * ·) ((mode_even hL j).2 x)

lemma parity.eval (hf : parity p false f) (hg : parity p false g) (r : Reaction) (e : ℝ) :
    parity p false (evaluate r f g e) := by
  constructor
  · intro x
    simp only [evaluate,arg,hf.1 x,hg.1 x,Bool.false_eq_true,↓reduceIte]
  intro x
  simp [evaluate,arg,hf.2 x,hg.2 x]

end FoldExit.Regularity
