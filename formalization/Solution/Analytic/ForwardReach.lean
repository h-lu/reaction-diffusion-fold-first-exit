module

public import Solution.Analytic.ExponentialStep

@[expose] public section

/-! # The first three mean derivatives from estimates on a right interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
variable {p : Model} {n k j l : ℕ} {r t s a b c R M A C L K : ℝ} {u v w y : X}
variable {g : Chart} {gp : GraphParams p} {fc : FoldChartParams p} {B : Box}
  {α β D Y : ℝ} {f d : ℝ → X} {o : ℝ → ℝ}
variable {hL : 0 < p.L}
variable {δ m : ℝ}
open FoldExit.Inner FoldExit.SmoothGraph
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {F₀ : ℕ → ℝ × X → H} {x y' : ℝ × X} {z : Contact} {ε ρ : ℝ}

def Reach (gp : GraphParams p) (F₀ : ℕ → ℝ × X → H) (n : ℕ) (x : ℝ × X) (δ C : ℝ) :=
  ∀ a ∈ Icc (0:ℝ) δ, x+a • ((1:ℝ),(0:X)) ∈ histSet gp ∧
    ‖F₀ n (x+a • ((1:ℝ),(0:X)))-F₀ 0 (x+a • ((1:ℝ),(0:X)))‖ ≤ C

omit [NormedSpace ℝ H] in
lemma Reach.base (hd : 0 ≤ δ) (h : Reach gp F₀ n x δ C) :
    ‖F₀ n x-F₀ 0 x‖ ≤ C := by simpa using (h 0 ⟨le_rfl,hd⟩).2

lemma reach_step (hf : controlled gp F₀ k) (hk : 2 ≤ k)
    (hc : 0 < C) (hd : 0 < δ) (hr : 0 < r) :
    ∃ M > (0:ℝ), ∀ n x, Reach gp F₀ n x δ (C*decay r n) →
      Reach gp (vary F₀) n x (δ/2) (M*decay (r/2) n) := by
  obtain ⟨M,hM,hb⟩ := step_estimate hf hk hc (half_pos hd) hr.le 1
  refine ⟨M,hM,?_⟩
  intro n x h a ha
  refine ⟨(h a ⟨ha.1,ha.2.trans (half_le_self hd.le)⟩).1,
    hb n _ (1,0) (by simp [Prod.norm_def]) ?_⟩
  intro t ht
  rw [add_assoc,← add_smul]
  exact h (a+t) ⟨add_nonneg ha.1 ht.1,by linarith only [ha.2,ht.2]⟩

lemma reach_three (hf : controlled gp F₀ 4) (hc : 0 < C) (hd : 0 < δ) (hr : 0 < r) :
    ∃ M > (0:ℝ), ∀ n x, Reach gp F₀ n x δ (C*decay r n) →
      ‖vary F₀ n x-vary F₀ 0 x‖ ≤ M*decay (r/8) n ∧
      ‖vary (vary F₀) n x-vary (vary F₀) 0 x‖ ≤ M*decay (r/8) n ∧
      ‖vary (vary (vary F₀)) n x-vary (vary (vary F₀)) 0 x‖ ≤ M*decay (r/8) n := by
  obtain ⟨K,hK,h₁⟩ := reach_step hf (by decide) hc hd hr
  obtain ⟨L,hL,h₂⟩ := reach_step hf.vary_step (by decide) hK (half_pos hd) (half_pos hr)
  obtain ⟨M,hM,h₃⟩ := reach_step hf.vary_step.vary_step (by decide) hL
    (half_pos (half_pos hd)) (half_pos (half_pos hr))
  refine ⟨max K (max L M),hK.trans_le (le_max_left _ _),?_⟩
  intro n x h
  have hh := h₁ n x h
  have hj := h₂ n x hh
  have ht := h₃ n x hj
  have hp : 0 ≤ max K (max L M) := hK.le.trans (le_max_left _ _)
  exact ⟨(hh.base (by positivity)).trans
      (mul_le_mul (le_max_left _ _) (decay_mono (by linarith) n) (decay_pos _ _).le hp),
    (hj.base (by positivity)).trans
      (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (decay_mono (by linarith) n)
        (decay_pos _ _).le hp),
    (ht.base (by positivity)).trans
      (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) (decay_mono (by linarith) n)
        (decay_pos _ _).le hp)⟩

end FoldExit.Analytic
