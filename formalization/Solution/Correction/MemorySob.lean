module

public import Solution.Correction.TransientSob

public section

/-! # Strong uniform regularity of the memory integral -/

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
variable {H : Patch h}

lemma fall_bound (hγ : 0 < γ) (hi : IntegrableOn U (Ici 0))
    (H : X →L[ℝ] X) (hu : ∀ t ≥ (0:ℝ), ‖H (U t)‖ ≤ fall γ t*C) :
    ‖H (∫ t in Ici (0:ℝ), U t)‖ ≤ 2/γ*C := by
  have hh := half_pos hγ
  have ha : IntegrableOn (fall γ) (Ici 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hh) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  rw [← H.integral_comp_comm hi]
  calc
    _ ≤ ∫ t in Ici (0:ℝ), fall γ t*C := by
      apply norm_integral_le_of_norm_le (ha.mul_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact hu t ht
    _ = _ := by
      unfold fall
      rw [integral_Ici_eq_integral_Ioi,integral_mul_const,integral_exp_mul_Ioi (neg_neg_of_pos hh),
        mul_zero,Real.exp_zero]
      ring

lemma Patch.memory_bound (H : Patch h) :
    ∃ C > (0:ℝ), ∀ {n x Z}, Transient H n x Z →
      IntegrableOn (memoryTrace p n (m.graph n) x Z) (Ici 0) →
      Sob p (order p) (memoryValue p n (m.graph n) x Z) C := by
  obtain ⟨C,hc,hu⟩ := H.memory_decay
  have hg : 0 < damping p B := h.W.slope
  refine ⟨2/damping p B*C,by positivity,?_⟩
  intro n x Z ht hi
  exact of_lift fun i => fall_bound hg hi (lift p i _) (fun t hs => lift_bound (hu ht t hs) i)

end FoldExit.Correction
