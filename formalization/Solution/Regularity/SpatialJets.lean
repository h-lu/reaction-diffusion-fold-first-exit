module

public import Solution.Spectral.Bridge
public import Solution.Spectral.Algebra

@[expose] public section

/-! # Uniform and mean-square estimates for spatial derivatives -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Regularity
open FoldExit.Spectral

open MeasureTheory
variable {p : Model} {f g u v : ℝ → ℝ} {w y : X} {D A B C M R K L t s : ℝ}
    {k i j n N : ℕ} {b : Bool}

def topBound (f : ℝ → ℝ) (A : ℝ) := ∀ x, |f x| ≤ A

def energy (p : Model) (f : ℝ → ℝ) :=
  (∫ x in -(p.L/2)..(p.L/2), f x ^ 2) / p.L

def squareBound (p : Model) (f : ℝ → ℝ) (A : ℝ) := energy p f ≤ A^2

def jet (P : (ℝ → ℝ) → ℝ → Prop) (k : ℕ) (f : ℝ → ℝ) (A D : ℝ) : Prop :=
  0 ≤ A ∧ 1 ≤ D ∧
  (∀ i ≤ k, Continuous (iteratedDeriv i f) ∧ P (iteratedDeriv i f) (A*D^i)) ∧
  ∀ i < k, Differentiable ℝ (iteratedDeriv i f)

abbrev SupJet := jet topBound
abbrev EnergyJet (p : Model) := jet (squareBound p)

variable {P : (ℝ → ℝ) → ℝ → Prop}

lemma jet.base (h : jet P k f A D) : Continuous f ∧ P f A := by
  simpa using h.2.2.1 0 (Nat.zero_le k)

lemma jet.zero (ha : 0 ≤ A) (hd : 1 ≤ D) (hf : Continuous f) (hh : P f A) :
    jet P 0 f A D := by
  refine ⟨ha,hd,?_,by simp⟩
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  simpa using And.intro hf hh

lemma jet.trim (h : jet P k f A D) (hn : n ≤ k) : jet P n f A D :=
  ⟨h.1,h.2.1,fun i hi => h.2.2.1 i (hi.trans hn),fun i hi => h.2.2.2 i (hi.trans_le hn)⟩

lemma jet.mono (h : jet P k f A D) (ha : A ≤ B)
    (hp : ∀ {F a b}, 0 ≤ a → a ≤ b → P F a → P F b) : jet P k f B D := by
  refine ⟨h.1.trans ha,h.2.1,?_,h.2.2.2⟩
  intro i hi
  have hd := pow_nonneg (zero_le_one.trans h.2.1) i
  exact ⟨(h.2.2.1 i hi).1,hp (mul_nonneg h.1 hd) (mul_le_mul_of_nonneg_right ha hd) (h.2.2.1 i hi).2⟩

lemma jet.succ (h : jet P (k+1) f A D) :
    Differentiable ℝ f ∧ jet P k (deriv f) (A*D) D := by
  refine ⟨by simpa using h.2.2.2 0 (Nat.succ_pos k),
    mul_nonneg h.1 (zero_le_one.trans h.2.1),h.2.1,?_,?_⟩
  · intro i hi
    simpa only [iteratedDeriv_succ',pow_succ',mul_assoc] using h.2.2.1 _ (Nat.succ_le_succ hi)
  intro i hi
  simpa only [iteratedDeriv_succ'] using h.2.2.2 _ (Nat.succ_lt_succ hi)

lemma jet.step (ha : 0 ≤ A) (hf : Differentiable ℝ f) (hh : P f A)
    (h : jet P k (deriv f) (A*D) D) : jet P (k+1) f A D := by
  refine ⟨ha,h.2.1,?_,?_⟩
  · rintro (_|i) hi
    · simpa using And.intro hf.continuous hh
    simpa only [iteratedDeriv_succ',pow_succ',mul_assoc] using h.2.2.1 i (Nat.le_of_succ_le_succ hi)
  rintro (_|i) hi
  · simpa using hf
  simpa only [iteratedDeriv_succ'] using h.2.2.2 i (Nat.lt_of_succ_lt_succ hi)

end FoldExit.Regularity
