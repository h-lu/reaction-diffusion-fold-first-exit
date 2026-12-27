module

public import Solution.Kernel.FutureBounds

@[expose] public section

/-! # Limit of observations with varying coefficients, starting values and cutoffs -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kernel
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Recovery MeasureTheory
variable {p : Model} {s t T a b c d L γ ε τ K C M r z : ℝ} {u v w : X}
  {U V W f g : ℝ → X} {A B D : ℝ → X →L[ℝ] X}
  {i j k : ℕ} {x y e h : ℕ → ℝ} {ξ η : ℕ → X} {α β : ℕ → ℝ → X →L[ℝ] X}

def Tests (β : ℕ → ℝ → X →L[ℝ] X) (B : ℝ → X →L[ℝ] X) :=
  ∀ t > (0:ℝ), ∀ v : X, ∀ ξ : ℕ → X, Tendsto ξ atTop (𝓝 v) →
    Tendsto (fun i => β i t (ξ i)) atTop (𝓝 (B t v))

lemma observed_limit {S : ℕ → Set ℝ}
    (ha : Stable γ A) (ha' : ∀ᶠ i in atTop, Stable γ (α i)) (hc : LocalLimit α A)
    (hb : ∀ᶠ i in atTop, Observer K (β i)) (hd : Tests β B)
    (hs : ∀ i, MeasurableSet (S i)) (ht : ∀ t > (0:ℝ), ∀ᶠ i in atTop, t ∈ S i)
    (hu : Tendsto ξ atTop (𝓝 u)) (p : Model) :
    Tendsto (fun i => ∫ t in Ioi (0:ℝ),
      (S i).indicator (fun r => β i r (evolution p (α i) (ξ i) r)) t)
      atTop (𝓝 (future p A B u)) := by
  let C := ‖u‖+1
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => Real.exp (-(γ/2)*t)*(K*C)) ?_ ?_
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (half_pos ha.pos)) 0).mul_const _) ?_
  · filter_upwards [ha',hb] with i hi hbi
    exact (hbi.apply continuous_id (evolution_cont p hi.cont (ξ i))).aestronglyMeasurable.indicator
      (hs i)
  · filter_upwards [ha',hb,hu.norm.eventually_le_const (lt_add_one _)] with i hi hbi hv
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t h => ?_
    exact (norm_indicator_le_norm_self _ _).trans (observed_decay hi hbi p h.le hv)
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t h => ?_
  refine (hd t h _ _ (ha.limit ha' hc p hu (tendsto_const_nhds (x:=t)))).congr' ?_
  exact (ht t h).mono fun _ hi => by simp only [indicator_of_mem hi]

lemma future_limit (ha : Stable γ A) (ha' : ∀ᶠ i in atTop, Stable γ (α i))
    (hc : LocalLimit α A) (hb : ∀ᶠ i in atTop, Observer K (β i)) (hd : Tests β B)
    (hu : Tendsto ξ atTop (𝓝 u)) (p : Model) :
    Tendsto (fun i => future p (α i) (β i) (ξ i)) atTop (𝓝 (future p A B u)) := by
  simpa only [future,indicator_univ] using observed_limit (S:=fun _ => univ) ha ha' hc hb hd
    (fun _ => MeasurableSet.univ) (fun _ _ => Eventually.of_forall fun _ => mem_univ _) hu p

lemma injected_limit (ha : Stable γ A) (ha' : ∀ᶠ i in atTop, Stable γ (α i))
    (hc : LocalLimit (fun i t => α i (x i+t)) A)
    (hb : ∀ᶠ i in atTop, Observer K (β i)) (hd : Tests (fun i t => β i (x i+t)) B)
    (hu : Tendsto ξ atTop (𝓝 u)) (ht : Tendsto (fun i => y i-x i) atTop atTop) (p : Model) :
    Tendsto (fun i => injected p (α i) (β i) (x i) (y i) (ξ i)) atTop (𝓝 (future p A B u)) := by
  have hh := observed_limit (S:=fun i => Iic (y i-x i)) ha
    (ha'.mono fun i hi => hi.shift (x i)) hc (hb.mono fun i hi => hi.shift (x i)) hd
    (fun _ => measurableSet_Iic) (fun t _ => ht.eventually (eventually_ge_atTop t)) hu p
  exact hh.congr' ((ht.eventually (eventually_ge_atTop 0)).mono fun i hi =>
    (partial_eq p _ _ _ (sub_nonneg.mp hi)).symm)

end FoldExit.Kernel
