module

public import Solution.Regularity.RecoverNorm

@[expose] public section

/-! # Rank-independent bounds for composition at fixed Sobolev order -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Regularity
open FoldExit.Spectral

open MeasureTheory
variable {p : Model} {f g u v : ℝ → ℝ} {w y : X} {D A B C M R K L t s : ℝ}
    {k i j n N : ℕ} {b : Bool}
variable {r : Reaction} {e : ℝ}
variable {c : ℕ → ℝ}

def react (p : Model) (r : Reaction) (e : ℝ) (w y : X) := bundle (pointwise p r e w y)

lemma projected_limit {H : ℝ × X × X → X} (h : ContinuousAt H (e,w,y)) :
    Tendsto (fun N => H (e,proj N w,proj N y)) atTop (𝓝 (H (e,w,y))) := by
  have ht : Tendsto (fun N => (e,proj N w,proj N y)) atTop (𝓝 (e,w,y)) :=
    tendsto_const_nhds.prodMk_nhds ((tendsto_proj w).prodMk_nhds (tendsto_proj y))
  exact h.tendsto.comp ht

lemma react_limit (hL : 0 < p.L) (h : regularOn r R)
    (hf : inDomain (value p w) (value p y) e R) :
    Tendsto (fun N => react p r e (proj N w) (proj N y)) atTop (𝓝 (react p r e w y)) := by
  unfold react
  apply projected_limit (H := fun q => bundle (pointwise p r q.1 q.2.1 q.2.2))
  exact
    (contDiffAt_pointwise (r := r) (u := w) (v := y) (e := e) hL
      (fun x _ => h _ (hf x))).continuousAt


lemma regularOn.control (hL : 0 < p.L) (h : regularOn r R) (k : ℕ) (C : ℝ) :
    ∃ M ≥ (1:ℝ), ∀ {D e : ℝ} {w y : X},
      (∀ N > (0:ℕ), inDomain (value p (proj N w)) (value p (proj N y)) e R) → 1 ≤ D → ‖w‖ ≤ C → ‖y‖ ≤ C →
      Sob p k w (C*D^k) → Sob p k y (C*D^k) →
      ∀ N > (0:ℕ), Sob p k (react p r e (proj N w) (proj N y)) (M*D^k) := by
  obtain ⟨B,hb,hb'⟩ := h.bound
  obtain ⟨A,ha,ha'⟩ := derivative_composition hL h k (embedding p*(2*C)) (2*C)
  refine ⟨2^(k+1)*(B+A),one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (by linarith only [ha,hb]),?_⟩
  intro D e w y hi hd hw hy hw' hy' N hn
  obtain ⟨hf,hf',hf''⟩ := projection_jets hL hw hw' hd hn
  obtain ⟨hg,hg',hg''⟩ := projection_jets hL hy hy' hd hn
  have hdom := hi N hn
  have hm := (pointwise_eq_reconCLM (r := r) (u := proj N w) (v := proj N y) (e := e) hL
    (fun x _ => (h _ (hdom x)).of_le (by simp))).1
  exact recover_norm hL ((value_even hL _).eval (value_even hL _) r e) hm
    (h.chain hdom hf hg).1 (fun x => hb' _ (hdom x)) (ha' hdom hf hg hf' hg' hf'' hg'')

theorem composition_scale (hL : 0 < p.L) (h : regularOn r R) (k : ℕ) (C : ℝ) :
    ∃ M ≥ (1:ℝ), ∀ {D e : ℝ} {w y : X},
      (∀ N, inDomain (value p (proj N w)) (value p (proj N y)) e R) →
      1 ≤ D → ‖w‖ ≤ C → ‖y‖ ≤ C → Sob p k w (C*D^k) → Sob p k y (C*D^k) →
      Sob p k (react p r e w y) (M*D^k) := by
  obtain ⟨M,hm,hb⟩ := h.control hL k C
  refine ⟨M,hm,?_⟩
  intro D e w y hi hd hw hy hw' hy'
  have h₀ := hi 0
  rw [proj_zero,proj_zero] at h₀
  apply (sob_closed p k (M*D^k)).mem_of_tendsto (react_limit hL h h₀)
  filter_upwards [eventually_ge_atTop 1] with N hn
  exact hb (fun N _ => hi N) hd hw hy hw' hy' N hn

end FoldExit.Regularity
