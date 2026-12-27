module

public import Solution.Regularity.SpatialJets

@[expose] public section

/-! # The product rule with at most one factor estimated in mean square -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Regularity
open FoldExit.Spectral

open MeasureTheory
variable {p : Model} {f g u v : ℝ → ℝ} {w y : X} {D A B C M R K L t s : ℝ}
    {k i j n N : ℕ} {b : Bool}

variable {P : (ℝ → ℝ) → ℝ → Prop}

lemma sup_mono (h : SupJet k f A D) (ha : A ≤ B) : SupJet k f B D :=
  h.mono ha fun _ hab hf x => (hf x).trans hab

lemma square_mono (h : EnergyJet p k f A D) (ha : A ≤ B) : EnergyJet p k f B D :=
  h.mono ha fun h₀ hab hf => le_trans hf (pow_le_pow_left₀ h₀ hab 2)

lemma square_add (hL : 0 < p.L) (hf : Continuous f) (hg : Continuous g)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (h : squareBound p f A) (h' : squareBound p g B) :
    squareBound p (f+g) (2*(A+B)) := by
  have hc := (hf.add hg).pow 2
  have hd := (hf.pow 2).add (hg.pow 2)
  have hi := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith only [hL] : -(p.L/2) ≤ p.L/2) (hc.intervalIntegrable _ _)
    ((continuous_const (y := (2:ℝ)) |>.mul hd).intervalIntegrable _ _)
    (fun x _ => by simp only [Pi.pow_apply,Pi.add_apply,Pi.mul_apply]; nlinarith only [sq_nonneg (f x-g x)])
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply] at hi
  erw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((hf.pow 2).intervalIntegrable _ _) ((hg.pow 2).intervalIntegrable _ _)] at hi
  have he : energy p (f+g) ≤ 2*(energy p f + energy p g) := by
    unfold energy
    rw [← add_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hi hL.le
  unfold squareBound at *
  linarith only [h,h',he,sq_nonneg A,sq_nonneg B,mul_nonneg ha hb]

lemma square_mul (hL : 0 < p.L) (hf : Continuous f) (hg : Continuous g)
    (h : topBound f A) (h' : squareBound p g B) : squareBound p (f*g) (A*B) := by
  have hi := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith only [hL] : -(p.L/2) ≤ p.L/2) (((hf.mul hg).pow 2).intervalIntegrable _ _)
    ((continuous_const (y := A^2) |>.mul (hg.pow 2)).intervalIntegrable _ _)
    (fun x _ => by
      simp only [Pi.pow_apply,Pi.mul_apply,mul_pow]
      have ht := pow_le_pow_left₀ (abs_nonneg _) (h x) 2
      rw [sq_abs] at ht
      exact mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  simp only [Pi.mul_apply,Pi.pow_apply] at hi
  rw [intervalIntegral.integral_const_mul] at hi
  unfold squareBound energy
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h' (sq_nonneg _))
  unfold energy
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi hL.le

structure AlgebraRule (P : (ℝ → ℝ) → ℝ → Prop) : Prop where
  mono : ∀ {f A B}, 0 ≤ A → A ≤ B → P f A → P f B
  add : ∀ {f g A B}, Continuous f → Continuous g → 0 ≤ A → 0 ≤ B → P f A → P g B →
    P (f+g) (2*(A+B))
  mul : ∀ {f g A B}, Continuous f → Continuous g → topBound f A → P g B → P (f*g) (A*B)

lemma square_rule (hL : 0 < p.L) : AlgebraRule (squareBound p) :=
  ⟨fun h₀ hab hf => le_trans hf (pow_le_pow_left₀ h₀ hab 2),square_add hL,square_mul hL⟩

lemma top_rule : AlgebraRule topBound := by
  refine ⟨fun _ hab hf x => (hf x).trans hab,?_,?_⟩
  · intro f g A B _ _ ha hb hf hg x
    exact (abs_add_le (f x) (g x)).trans ((add_le_add (hf x) (hg x)).trans
      (by linarith only [ha,hb]))
  intro f g A B _ _ hf hg x
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (hf x) (hg x) (abs_nonneg _) ((abs_nonneg _).trans (hf x))

end FoldExit.Regularity
