module

public import Solution.Analytic.ForwardReach

@[expose] public section

/-! # One-sided analytic tests for motion in the slow variable -/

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

structure Patch (hL : 0 < p.L) (gp : GraphParams p) (v w : X) (α β r δ ε D : ℝ) : Prop where
  room : ε ≤ β-α
  size : ‖w‖ ≤ D
  arc : ∀ s ∈ Icc (0:ℝ) ε, SmallArc hL gp (v+s • (-w)) α β r δ

variable {q : Patch hL gp v w α β r δ ε D}

lemma Patch.initial (q : Patch hL gp v w α β r δ ε D) (he : 0 < ε) :
    SmallArc hL gp v α β r δ := by simpa using q.arc 0 ⟨le_rfl,he.le⟩

def ValueTest (hL : 0 < p.L) (gp : GraphParams p) (F₀ : ℕ → ℝ × X → H)
    (r δ C : ℝ) :=
  ∀ {v α β}, SmallArc hL gp v α β r δ → ∀ n, ∀ a ∈ Icc α β,
    ‖F₀ n (a,v)-F₀ 0 (a,v)‖ ≤ C*decay r n

lemma value_tests (hL : 0 < p.L) (h : Size gp δ A C) (r : ℝ) :
    ∃ K > (0:ℝ), ValueTest hL gp (extended hL gp) r δ K ∧
      ValueTest hL gp (jointGraph hL gp) r δ K := by
  obtain ⟨M,hM,hg⟩ := exponential_graph gp hL h
  refine ⟨M,hM,?_,?_⟩
  · intro v α β q n a ha
    have hx : (a,v) ∈ Inner.domain gp := domain_iff.mpr ⟨q.mean a ha,q.slow⟩
    rw [norm_sub_rev,(extended_eq hL 0 hx).eq_of_nhds,(extended_eq hL n hx).eq_of_nhds,
      Real.norm_eq_abs]
    exact (hg q n a ha).2
  intro v α β q n a ha
  rw [norm_sub_rev]
  exact (hg q n a ha).1

omit [NormedSpace ℝ H] in
lemma Patch.reach (q : Patch hL gp v w α β r δ ε D) (he : 0 < ε)
    (h : ValueTest hL gp F₀ r δ K) (n : ℕ) :
    Reach gp F₀ n (α,v) ε (K*decay r n) := by
  intro a ha
  have ha' : α+a ∈ Icc α β := ⟨le_add_of_nonneg_right ha.1,
    by linarith only [q.room,ha.2]⟩
  have hi : (α,v)+a • ((1:ℝ),(0:X)) = (α+a,v) := by simp [Prod.smul_mk,Prod.mk_add_mk]
  rw [hi]
  exact ⟨hist_mem.mpr (q.initial he).inside,h (q.initial he) _ _ ha'⟩

lemma derivative_test (hf : controlled gp F₀ 4) (h : ValueTest hL gp F₀ r δ K)
    (hk : 0 < K) (he : 0 < ε) (hr : 0 < r) (D : ℝ) :
    ∃ M > (0:ℝ), ∀ {v w α β}, Patch hL gp v w α β r δ ε D →
      ∀ n, ∀ a ∈ Icc α β, ‖fderiv ℝ (F₀ n) (a,v) (0,w)-
        fderiv ℝ (F₀ 0) (a,v) (0,w)‖ ≤ M*decay (r/2) n := by
  obtain ⟨M,hM,hd⟩ := step_estimate hf (by decide) hk he hr.le D
  refine ⟨M,hM,?_⟩
  intro v w α β q n a ha
  have hh : ‖-((0:ℝ),w)‖ ≤ D := by simpa [Prod.norm_def] using q.size
  have hb := hd n (a,v) (-((0:ℝ),w)) hh
  rw [map_neg,map_neg,neg_sub_neg,norm_sub_rev] at hb
  apply hb
  intro s hs
  have hi : (a,v)+s • (-((0:ℝ),w)) = (a,v+s • (-w)) := by
    ext <;> simp
  rw [hi]
  exact ⟨hist_mem.mpr (q.arc s hs).inside,h (q.arc s hs) n a ha⟩

end FoldExit.Analytic
