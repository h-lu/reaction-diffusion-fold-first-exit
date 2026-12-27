module

public import Solution.Stationary.ContinuousDirection

@[expose] public section

/-! # The elliptic equation for the time integral of a stable autonomous evolution -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Stationary

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


def inverse (p : Model) (Z : X →L[ℝ] X) (w : X) :=
  ∫ t in Ioi (0:ℝ), evolution p (fun _ => Z) w t

lemma integral_exists (hz : Kernel.Stable γ (fun _ => Z)) (p : Model) (w : X) :
    IntegrableOn (evolution p (fun _ => Z) w) (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (half_pos hz.pos)) 0).mul_const ‖w‖).mono'
    (evolution_cont p hz.cont w).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => hz.decay p ht.le w)

lemma evolution_zero (hz : Kernel.Stable γ (fun _ => Z)) (p : Model) (w : X) :
    Tendsto (evolution p (fun _ => Z) w) atTop (𝓝 0) := by
  have ht := Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos (half_pos hz.pos))).mpr tendsto_id)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 0).mono fun _ ht => hz.decay p ht w) ?_
  simpa only [Function.comp_def,id_eq,zero_mul] using ht.mul_const ‖w‖

lemma inverse_balance (hz : Kernel.Stable γ (fun _ => Z)) (p : Model) (w : X) (j : ℕ) :
    μ p j * inverse p Z w j - Z (inverse p Z w) j = w j := by
  let U := evolution p (fun _ => Z) w
  let L := coordCLM j
  let H := L.comp Z
  have hi := integral_exists hz p w
  have hc : Continuous U := evolution_cont p hz.cont w
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivAt (fun t => L (U t))
      (-μ p j * L (U t) + H (U t)) t := by
    intro t ht
    have ht' : 0 < t := ht
    have hu := evolution_spec p hz.cont w (ht'.trans (lt_add_one t)).le
    exact hasDerivAt_coord_mild hu (Z.continuous.comp hc).continuousOn ⟨ht',lt_add_one _⟩ j
  have ha : Tendsto (fun t => L (U t)) atTop (𝓝 0) := by
    simpa only [U,Function.comp_def,map_zero] using (L.continuous.tendsto _).comp (evolution_zero hz p w)
  have h₁ := (L.integrable_comp hi).const_mul (-μ p j)
  have h₂ := H.integrable_comp hi
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    (L.continuous.comp hc).continuousAt.continuousWithinAt hd (h₁.add h₂) ha
  have h₀ : U 0 = w := (evolution_spec p hz.cont w le_rfl).1
  rw [integral_add h₁ h₂,integral_const_mul,Function.comp_apply,h₀,zero_sub] at he
  change -μ p j * (∫ t in Ioi (0:ℝ), L (U t)) + (∫ t in Ioi (0:ℝ), H (U t)) = -L w at he
  rw [L.integral_comp_comm hi,H.integral_comp_comm hi] at he
  change μ p j * L (inverse p Z w) - H (inverse p Z w) = L w
  change -μ p j * L (inverse p Z w) + H (inverse p Z w) = -L w at he
  linarith only [he]

lemma inverse_lap (hz : Kernel.Stable γ (fun _ => Z)) (p : Model) (w : X) :
    lap p (inverse p Z w) (-(w + Z (inverse p Z w))) := by
  intro j
  rw [lp.coeFn_neg,Pi.neg_apply,lp.coeFn_add,Pi.add_apply,neg_mul]
  exact congrArg Neg.neg (eq_add_of_sub_eq (inverse_balance hz p w j)).symm

lemma observed_inverse (hz : Kernel.Stable γ (fun _ => Z)) (p : Model) (w : X)
    (Y : X →L[ℝ] X) (c : ℝ) :
    future p (fun _ => Z) (fun _ => Y) (c • w) = c • Y (inverse p Z w) := by
  rw [future,inverse,← Y.integral_comp_comm (integral_exists hz p w),← integral_smul]
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  dsimp only
  rw [hz.scale p w c ht.le,map_smul]

end FoldExit.Stationary
