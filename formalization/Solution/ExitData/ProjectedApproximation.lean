module

public import Solution.ExitData.SmoothPair

@[expose] public section

/-! # Spatial regularity from rapid approximation by projected fields -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ExitData
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
open FoldExit.FiniteValue
variable {d₀ : RangeData h}
variable {z : Contact} {ι : Type} {D' : Type} [NormedAddCommGroup D']
  {U₁ U₂ : Test d₀ → X}
variable {s₀ : ι → ℝ} {V₁ V₂ Y₁ Y₂ : ι → X} {c₁ c₂ : ι → ℝ} {rank : ι → ℕ}

lemma decay_of_approximation (hL : 0 < p.L) (hC : 0 ≤ C) (hb : ∀ i, ‖V₂ i‖ ≤ C)
    (ha : ∀ l : ℕ, ∃ A ≥ (0:ℝ), ∀ i n, ∃ w : X,
      proj n w = w ∧ ‖w-V₂ i‖ ≤ A/q p n^l) :
    regularFamily p V₂ := by
  apply regular_of
  intro j
  obtain ⟨A,hA,he⟩ := ha (j+1)
  let D := A+C*q p 0^(j+1)
  have hd : 0 ≤ D := add_nonneg hA (mul_nonneg hC (pow_pos (q_pos _ _) _).le)
  refine ⟨Real.sqrt (D^2*totalMass p)+1,by positivity,?_⟩
  intro i
  refine (sum_modes hL hd ?_).mono (le_add_of_nonneg_right zero_le_one)
  intro n
  by_cases hn : n = 0
  · subst n
    have hq := pow_pos (q_pos p 0) (j+1)
    have hc : |V₂ i 0| ≤ C :=
      (lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (V₂ i) 0).trans (hb i)
    exact hc.trans ((le_div_iff₀ hq).mpr (le_add_of_nonneg_left hA))
  obtain ⟨w,hp,hw⟩ := he i n
  have hz : w n = 0 := by
    have hh := congrArg (fun w : X => w n) hp
    simpa [proj_apply,hn] using hh.symm
  rw [norm_sub_rev] at hw
  have hh := (lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (V₂ i-w) n).trans hw
  simp only [lp.coeFn_sub,Pi.sub_apply,hz,sub_zero,Real.norm_eq_abs] at hh
  exact hh.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right
    (mul_nonneg hC (pow_pos (q_pos _ _) _).le)) (pow_pos (q_pos _ _) _).le)

abbrev action (fc : FoldChartParams p) (n : ℕ) (a : ℝ) (v w : X) :=
  fderiv ℝ ((buildChart fc n).fluct a) v w

lemma action_eq (fc : FoldChartParams p) (n : ℕ) (a : ℝ) (hv : ‖v‖ < fc.fb.gp.R_g)
    (w : X) : action fc n a v w = fderiv ℝ (fastMap fc n) (a,v) (0,w) := by
  obtain ⟨K,h⟩ := surface_bounds fc
  exact surface_v ((h.point n a hv).diff (by decide)) w

lemma action_regular (fc : FoldChartParams p)
    (hc : ∀ i, ‖V₂ i‖ ≤ fc.fb.gp.R_g/4) (hv : regularFamily p V₂)
    (hy : regularFamily p Y₂) (c : ι → ℝ) :
    regularFamily p (fun i => action fc 0 (c i) (V₂ i) (Y₂ i)) := by
  have hg (i) : ‖V₂ i‖ < fc.fb.gp.R_g := (hc i).trans_lt (by linarith only [fc.fb.gp.hR_pos])
  obtain ⟨C,hC,hb⟩ := hy 0
  have hp := fc.fb.gp.hC_v_pos
  refine decay_of_approximation fc.fb.hL (mul_nonneg hp.le (zero_le_one.trans hC))
    (fun i => (fluct_derivative fc 0 (c i) (hg i) _).2.2.trans
      (mul_le_mul_of_nonneg_left (hb i).norm hp.le)) ?_
  intro l
  obtain ⟨j,hj⟩ := (surface_comparison fc.fb.hL fc.fb.gp).slow
    (surface_control fc.fb.hL fc.fb.gp) (by decide) l
  obtain ⟨M,hM,hm⟩ := hv j
  obtain ⟨L,hL,hl⟩ := hy j
  obtain ⟨A,hA,ha⟩ := hj (max M L) (hM.trans (le_max_left _ _))
  refine ⟨A,hA,?_⟩
  intro i n
  refine ⟨_,(fluct_derivative fc n (c i) (hg i) (Y₂ i)).1,?_⟩
  change ‖action fc n _ _ _ - action fc 0 _ _ _‖ ≤ _
  rw [action_eq _ _ _ (hg i),action_eq _ _ _ (hg i)]
  exact ha n _ _ _ (hc i) ((hm i).mono (le_max_left _ _)) ((hl i).mono (le_max_right _ _))

end FoldExit.ExitData
