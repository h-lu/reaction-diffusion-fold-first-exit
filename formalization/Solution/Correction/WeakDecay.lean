module

public import Solution.Correction.TransientBound

public section

/-! # Decay in the dual norm and a stationary comparison -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}

lemma weak_decay (hγ : 0 < γ) (ha : 0 ≤ A)
    (hm : mild p n 1 0 (Icc 0 T) w V U) (hv : ContinuousOn V (Icc 0 T))
    (hw : weak p k w ≤ C)
    (he : ∀ t ∈ Icc 0 T, weak p k (V t-(-γ) • U t) ≤
      fall γ t*A+γ/4*weak p k (U t)) (ht : t ∈ Icc 0 T) :
    weak p k (U t) ≤ fall γ t*(2*(C+2/γ*A)) := by
  obtain ⟨s,hs,hs'⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩
    (((lower p (k+2)).continuous.comp_continuousOn hm.2.1).norm)
  refine lifted_decay (fun _ : Unit => lower p (k+2)) (n := n)
    (fun _ y hy => by rw [← lower_proj,hy]) (fun _ _ ht => lower_heat _ _ ht) hγ ha
    ((weak_nonneg p k w).trans hw) hm hv (fun _ => hw)
    ⟨_,weak_nonneg p k (U s),fun t ht _ => hs' ht⟩ ?_ t ht ()
  intro x hx D _ hu _
  exact (he _ hx).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (hu ()) (by positivity))).trans_eq
    (by ring))

lemma stationary (hp : proj n u = u) (hl : lap p u (-v)) (ht : 0 ≤ T) :
    mild p n 1 0 (Icc 0 T) u (fun _ => v) (fun _ => u) := by
  refine mild_of_hasDerivAt_lap (y := fun _ => u) ht continuousOn_const continuousOn_const
    (fun _ _ => hp) ?_
  intro t _ j
  have hh := hl j
  rw [lp.coeFn_neg,Pi.neg_apply] at hh
  dsimp only
  rw [← hh,neg_add_cancel]
  exact hasDerivAt_const _ _

lemma energy_inverse (hγ : 0 < γ) (hl : lap p u (-v))
    (j : ℕ) : γ * ‖lower p j u‖ ≤ ‖lower p j (v-(-γ) • u)‖ := by
  have ht (i : ℕ) : |(γ • lower p j u) i| ≤ |lower p j (v-(-γ) • u) i| := by
    have hh := hl i
    rw [lp.coeFn_neg,Pi.neg_apply,neg_mul,neg_inj] at hh
    rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lower_apply,lower_apply,lp.coeFn_sub,Pi.sub_apply,
      lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hh,neg_mul,sub_neg_eq_add,← add_mul,mul_div_assoc,
      abs_mul,abs_mul,abs_of_pos hγ,abs_of_pos (add_pos_of_nonneg_of_pos (mu_nonneg p i) hγ)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mu_nonneg p _)) (abs_nonneg _)
  have hh := Analytic.compare_norm ht
  rwa [norm_smul,Real.norm_of_nonneg hγ.le] at hh

end FoldExit.Correction
