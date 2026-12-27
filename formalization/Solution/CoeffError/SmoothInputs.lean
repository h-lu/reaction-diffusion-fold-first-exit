module

public import Solution.CoeffError.PositivePair

@[expose] public section

/-! # Families with uniform bounds at each fixed spatial order -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.CoeffError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Regularity FoldExit.Smoothing FoldExit.SmoothGraph FoldExit.Inner
variable {ι H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {p : Model} {gp : GraphParams p} {s : ι → ℝ} {N : ι → ℕ} {l j k : ℕ}
  {a b : ι → ℝ} {u v w y : ι → X} {f : ℕ → ℝ × X → H} {L : ℝ}

def regularFamily (p : Model) (v : ι → X) :=
  ∀ j : ℕ, ∃ A ≥ (1:ℝ), ∀ i, Sob p j (v i) A

lemma regular_of (h : ∀ j : ℕ, ∃ A > (0:ℝ), ∀ i, Sob p j (v i) A) :
    regularFamily p v := by
  intro j
  obtain ⟨A,ha,hb⟩ := h j
  exact ⟨1+A,le_add_of_nonneg_right ha.le,fun i => (hb i).mono (le_add_of_nonneg_left zero_le_one)⟩

lemma regularFamily.add (h : regularFamily p v) (h' : regularFamily p w) :
    regularFamily p (fun i => v i+w i) := by
  intro j
  obtain ⟨A,ha,hb⟩ := h j
  obtain ⟨B,hB,hb'⟩ := h' j
  exact ⟨A+B,by linarith,fun i => sob_add (hb i) (hb' i)⟩

lemma regularFamily.smul (h : regularFamily p v) (g : paired s a b) :
    regularFamily p (fun i => b i • v i) := by
  apply regular_of
  intro j
  obtain ⟨A,ha,hb⟩ := h j
  obtain ⟨K,hK,h⟩ := g
  refine ⟨K*A,by positivity,fun i => (sob_smul (hb i) _).mono ?_⟩
  rw [← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h i).2.1 (zero_le_one.trans ha)

structure Inputs (gp : GraphParams p) (s : ι → ℝ) (a b : ι → ℝ) (u v : ι → X) : Prop where
  close : paired s (fun i => (a i,u i)) (fun i => (b i,v i))
  left : ∀ i, ‖u i‖ ≤ gp.R_g / 4
  right : ∀ i, ‖v i‖ ≤ gp.R_g / 4
  full : regularFamily p v

lemma Inputs.shift (h : Inputs gp s a b u v) (ρ : ℝ) :
    Inputs gp s (fun _ => ρ) (fun _ => ρ) u v := by
  refine ⟨?_,h.left,h.right,h.full⟩
  refine (paired.constant h.close.nn ρ).pair ?_
  obtain ⟨C,hc,h⟩ := h.close
  exact ⟨C,hc,fun i => ⟨(norm_snd_le _).trans (h i).1,(norm_snd_le _).trans (h i).2.1,
    (norm_snd_le ((a i,u i)-(b i,v i))).trans (h i).2.2⟩⟩

lemma Inputs.domain (h : Inputs gp s a b u v) (i : ι) :
    (a i,u i) ∈ histSet gp ∧ (b i,v i) ∈ histSet gp := by
  have hr : gp.R_g/4 < gp.R_g := by linarith only [gp.hR_pos]
  exact ⟨hist_mem.mpr ((h.left i).trans_lt hr),hist_mem.mpr ((h.right i).trans_lt hr)⟩

end FoldExit.CoeffError
