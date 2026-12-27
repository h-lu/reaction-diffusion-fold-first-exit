module

public import Solution.Sampling.CoolingLimits

@[expose] public section

/-! # A single integral representation, including the two endpoint samples -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sampling
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}
open FoldExit.Sensitivity FoldExit.Correction
variable {W : Domain ip B m}
open FoldExit.Tails
open FoldExit.Homogeneous
variable {φ : Reaction} {h : State} {Y Z₁ Z₂ : ℝ → X}
variable {θ : ℝ} {I : Leakage.Branch} {H : Setup ip B m E b θ I}
open FoldExit.Curvature
variable {lam : Option ℝ} {x : Input}
variable {ws : ι → X} {τ : ι → ℝ}

def observed (p : Model) (g : Chart) (w : X) (a : ℝ) (lam : Option ℝ) (s : ℝ) :=
  match lam with
  | none => flat a
  | some t => if t = 0 then g.lower w else chilled p g a w (s/t)

lemma unit_mass (y : X) :
    (2:ℕ) • (∫ s in Ici (0:ℝ), Real.exp (-2*s) • y) = y := by
  rw [integral_smul_const,integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0),mul_zero,Real.exp_zero,two_smul ℕ,
    ← add_smul]
  norm_num

lemma sample_formula (p : Model) (g : Chart) (w : X) (a : ℝ) (lam : Option ℝ) :
    sample g w a (chilled p g a w) lam =
      (2:ℕ) • (∫ s in Ici (0:ℝ), Real.exp (-2*s) • observed p g w a lam s) := by
  cases lam with
  | none => exact (unit_mass _).symm
  | some t =>
    by_cases ht : t = 0
    · simp only [sample,observed,ht,ite_true,unit_mass]
    simp only [sample,observed,ht,ite_false]

lemma Cooling.observed_limit (h : Cooling ip B g a w) {ws : ℕ → X} {r : ℕ → ℝ}
    (hi : ∀ᶠ i in atTop, Cooling ip B g a (ws i)) (hw : Tendsto ws atTop (𝓝 w))
    (hb : 0 < B.b) (ht : ∀ᶠ i in atTop, 0 < r i) (hr : approaches r lam)
    (hl : allowed lam) (hs : 0 < s) :
    Tendsto (fun i => chilled p g a (ws i) (s/r i)) atTop (𝓝 (observed p g w a lam s)) := by
  have hp := ht.mono fun i hi' => div_nonneg hs.le hi'.le
  cases lam with
  | none =>
    change Tendsto r atTop atTop at hr
    rw [observed,← h.start]
    apply h.finite_limit hi hw hp le_rfl
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using hr.inv_tendsto_atTop.const_mul s
  | some u =>
    change Tendsto r atTop (𝓝 u) at hr
    change 0 ≤ u at hl
    rw [observed]
    split
    · subst u
      apply h.infinite_limit hi hw hb
      have hr' : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hr,ht⟩
      simpa only [div_eq_mul_inv,Function.comp_def] using (tendsto_const_mul_atTop_of_pos hs).mpr
        ((tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).comp hr')
    next hu =>
      exact h.finite_limit hi hw hp (div_nonneg hs.le hl) (tendsto_const_nhds.div hr hu)

end FoldExit.Sampling
