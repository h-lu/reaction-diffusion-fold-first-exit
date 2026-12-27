module

public import Solution.CoeffError.SlowVariation

@[expose] public section

/-! # Uniform estimates on paired families and their products -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.CoeffError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {ι H H' : Type} [NormedAddCommGroup H] [NormedAddCommGroup H']
  {s : ι → ℝ} {f g u v : ι → H} {f' g' : ι → H'} {a b c d : ι → ℝ} {C D : ℝ}

def paired (s : ι → ℝ) (f g : ι → H) :=
  ∃ C > (0:ℝ), ∀ i, ‖f i‖ ≤ C ∧ ‖g i‖ ≤ C ∧ ‖f i-g i‖ ≤ C*s i

lemma paired.nn (h : paired s f g) (i : ι) : 0 ≤ s i := by
  obtain ⟨C,hc,h⟩ := h
  exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (h i).2.2) hc

lemma pair_of (hc : 0 < C) (h : ∀ i, ‖f i‖ ≤ C ∧ ‖g i‖ ≤ C)
    (hd : 0 < D) (e : ∀ i, ‖f i-g i‖ ≤ D*s i) : paired s f g := by
  refine ⟨max C D,hc.trans_le (le_max_left _ _),fun i =>
    ⟨(h i).1.trans (le_max_left _ _),(h i).2.trans (le_max_left _ _),
     (e i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)⟩⟩
  exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (e i)) hd

lemma paired.constant (hs : ∀ i, 0 ≤ s i) (x : H) : paired s (fun _ => x) (fun _ => x) := by
  refine ⟨1+‖x‖,by positivity,fun i => ⟨le_add_of_nonneg_left zero_le_one,
    le_add_of_nonneg_left zero_le_one,?_⟩⟩
  rw [sub_self,norm_zero]
  exact mul_nonneg (by positivity) (hs i)

lemma paired.congr (h : paired s f g) (e : ∀ i, f i = u i) (e' : ∀ i, g i = v i) :
    paired s u v := by rwa [← funext e,← funext e']

lemma paired.pair (h : paired s f g) (h' : paired s f' g') :
    paired s (fun i => (f i,f' i)) (fun i => (g i,g' i)) := by
  have hs := h.nn
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,h'⟩ := h'
  refine ⟨max C D,hc.trans_le (le_max_left _ _),?_⟩
  intro i
  simp only [Prod.mk_sub_mk,Prod.norm_def]
  exact ⟨max_le_max (h i).1 (h' i).1,max_le_max (h i).2.1 (h' i).2.1,
    (max_le_max (h i).2.2 (h' i).2.2).trans_eq (max_mul_of_nonneg _ _ (hs i)).symm⟩

lemma paired.add (h : paired s f g) (h' : paired s u v) :
    paired s (fun i => f i+u i) (fun i => g i+v i) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,h'⟩ := h'
  refine ⟨C+D,by positivity,fun i => ⟨(norm_add_le _ _).trans (add_le_add (h i).1 (h' i).1),
    (norm_add_le _ _).trans (add_le_add (h i).2.1 (h' i).2.1),?_⟩⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h i).2.2 (h' i).2.2)

lemma paired.neg (h : paired s f g) : paired s (fun i => -f i) (fun i => -g i) := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc,fun i => ?_⟩
  rw [norm_neg,norm_neg,neg_sub_neg,norm_sub_rev]
  exact h i

lemma paired.sub (h : paired s f g) (h' : paired s u v) :
    paired s (fun i => f i-u i) (fun i => g i-v i) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma paired.smul [NormedSpace ℝ H] (h : paired s a b) (h' : paired s f g) :
    paired s (fun i => a i • f i) (fun i => b i • g i) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,h'⟩ := h'
  refine pair_of (C := C*D) (by positivity) ?_ (D := 2*C*D) (by positivity) ?_
  · intro i
    rw [norm_smul,norm_smul]
    exact ⟨mul_le_mul (h i).1 (h' i).1 (norm_nonneg _) hc.le,
      mul_le_mul (h i).2.1 (h' i).2.1 (norm_nonneg _) hc.le⟩
  intro i
  apply (norm_sub_le_norm_sub_add_norm_sub _ (a i • g i) _).trans
  rw [← smul_sub,← sub_smul,norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul (h i).1 (h' i).2.2 (norm_nonneg _) hc.le)
    (mul_le_mul (h i).2.2 (h' i).2.1 (norm_nonneg _) ((norm_nonneg _).trans (h i).2.2))).trans_eq
      (by ring)

lemma paired.mul (h : paired s a b) (h' : paired s c d) :
    paired s (fun i => a i*c i) (fun i => b i*d i) := h.smul h'

end FoldExit.CoeffError
