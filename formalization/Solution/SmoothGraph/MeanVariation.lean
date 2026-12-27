module

public import Solution.SmoothGraph.TwoIncrements

@[expose] public section

/-! # Short differences in the mean coordinate and iterated derivatives -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothGraph
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails MeasureTheory
variable {p : Model} {k i j n N l : ℕ} {d s t T C L A K M R e a η : ℝ}
    {w y v : X} {gp : GraphParams p}
open scoped BoundedContinuousFunction
open FoldExit.Inner
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℕ → ℝ × X → E} {x x' : ℝ × X} {hL : 0 < p.L} {B D : ℝ}

def vary (f : ℕ → ℝ × X → E) (n : ℕ) (x : ℝ × X) := fderiv ℝ (f n) x (1,0)

lemma controlled.vary_step (h : controlled gp f (k+1)) : controlled gp (vary f) k := by
  obtain ⟨C,hc,h⟩ := h
  let L := ContinuousLinearMap.apply ℝ E ((1:ℝ),(0:X))
  have hl : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun m => by
    change ‖m ((1:ℝ),(0:X))‖ ≤ 1*‖m‖
    simpa [Prod.norm_def] using m.le_opNorm (1,0))
  exact ⟨C,hc,fun n x hx => (h n x hx).derivative.post L hl⟩

lemma precise.vary_step (h : precise gp f) (hj : controlled gp f k) (hk : 2 ≤ k) :
    precise gp (vary f) := by
  intro l
  obtain ⟨j,hb⟩ := h.direction hj hk l
  refine ⟨j,fun A _ => ?_⟩
  obtain ⟨K,hK,hb'⟩ := hb (max 1 A) (le_max_left _ _)
  refine ⟨K,hK,fun n x hx hy => hb' n x (1,0) (fun t _ => ?_) ?_⟩
  · simp only [Prod.snd_add,Prod.smul_snd,smul_zero,add_zero]
    exact ⟨hx,hy.mono (le_max_right _ _)⟩
  · simp [Prod.norm_def]

lemma vary_eq (h : DifferentiableAt ℝ (f n) (a,v)) :
    vary f n (a,v) = deriv (fun t => f n (t,v)) a :=
  (h.hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a v))).deriv.symm

lemma mean_jets (h : controlled gp f 4) (hv : ‖v‖ < gp.R_g) (n : ℕ) (a : ℝ) :
    vary (vary f) n (a,v) = iteratedDeriv 2 (fun t => f n (t,v)) a ∧
    vary (vary (vary f)) n (a,v) = iteratedDeriv 3 (fun t => f n (t,v)) a := by
  obtain ⟨_,_,h₂⟩ := h.vary_step.vary_step
  obtain ⟨_,_,h₁⟩ := h.vary_step
  obtain ⟨_,_,h₀⟩ := h
  have he (t : ℝ) : vary f n (t,v) = deriv (fun s => f n (s,v)) t :=
    vary_eq (f := f) (n := n) (a := t) ((h₀ n (t,v) (hist_mem.mpr hv)).diff (by decide))
  have hd (t : ℝ) : vary (vary f) n (t,v) = iteratedDeriv 2 (fun s => f n (s,v)) t := by
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    refine (vary_eq (f := vary f) (n := n) (a := t) ((h₁ n (t,v) (hist_mem.mpr hv)).diff (by decide))).trans ?_
    exact congrArg (fun u : ℝ → E => deriv u t) (funext he)
  refine ⟨hd a,?_⟩
  rw [iteratedDeriv_succ]
  refine (vary_eq (f := vary (vary f)) (n := n) (a := a) ((h₂ n (a,v) (hist_mem.mpr hv)).diff (by decide))).trans ?_
  exact congrArg (fun u : ℝ → E => deriv u a) (funext hd)

lemma precise.slow (h : precise gp f) (hj : controlled gp f k) (hk : 2 ≤ k) (l : ℕ) :
    ∃ j : ℕ, ∀ A : ℝ, 1 ≤ A → ∃ K ≥ (0:ℝ), ∀ n a (v w : X),
      ‖v‖ ≤ gp.R_g/4 → Sob p j v A → Sob p j w A →
      ‖fderiv ℝ (f n) (a,v) (0,w) - fderiv ℝ (f 0) (a,v) (0,w)‖ ≤ K/q p n^l := by
  obtain ⟨j,hb⟩ := h.direction hj hk l
  refine ⟨j,fun A ha => ?_⟩
  have ha' := one_pos.trans_le ha
  have hr := gp.hR_pos
  let d := min 1 (gp.R_g/4/A)
  have hd : 0 < d := lt_min one_pos (by positivity)
  have hd' : d*A ≤ gp.R_g/4 := (le_div_iff₀ ha').mp (min_le_right _ _)
  obtain ⟨K,hK,hb'⟩ := hb (A+A) (ha.trans (le_add_of_nonneg_right ha'.le))
  refine ⟨K/d,by positivity,?_⟩
  intro n a v w hv hy hw
  have he : d*A ≤ A := mul_le_of_le_one_left ha'.le (min_le_left _ _)
  have hs := sob_smul hw d
  rw [abs_of_pos hd] at hs
  have hb₁ : ‖((0:ℝ),d • w)‖ ≤ A+A := by
    simpa [Prod.norm_def] using hs.norm.trans (he.trans (le_add_of_nonneg_right ha'.le))
  have ht : ∀ t ∈ Icc (0:ℝ) 1,
      ‖((a,v)+t • ((0:ℝ),d • w)).2‖ ≤ gp.R_g/2 ∧
      Sob p j ((a,v)+t • ((0:ℝ),d • w)).2 (A+A) := by
    intro t ht
    have ht' := sob_smul hs t
    rw [abs_of_nonneg ht.1] at ht'
    have h₁ := mul_le_of_le_one_left (mul_nonneg hd.le ha'.le) ht.2
    refine ⟨(norm_add_le _ _).trans ((add_le_add hv (ht'.norm.trans (h₁.trans hd'))).trans_eq
      (by ring)),(sob_add hy ht').mono (add_le_add le_rfl (h₁.trans he))⟩
  have H := hb' n (a,v) (0,d • w) ht hb₁
  rw [show ((0:ℝ),d • w) = d • ((0:ℝ),w) by simp,map_smul,map_smul,← smul_sub,
    norm_smul,Real.norm_of_nonneg hd.le] at H
  rw [div_right_comm,le_div_iff₀ hd,mul_comm]
  exact H

end FoldExit.SmoothGraph
