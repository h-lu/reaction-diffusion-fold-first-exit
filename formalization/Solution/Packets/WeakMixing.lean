module

public import Solution.Packets.PulseSquare

@[expose] public section

/-! # Multiplication of a negative-order pulse by a converging field -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Packets
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
open FoldExit.SmoothInput
variable {D₁ : Box} {τ : ℕ → ℝ}
open FoldExit.Homogeneous FoldExit.Dual
variable {A D L : ℝ} {f f' : ℝ → X} {ι : Type} {l₀ : Filter ι}
open MeasureTheory
variable {G : Chart} {V : ℕ → ℝ → X} {F : ℝ → X}

lemma weak_multiply (hl : 0 < p.L) (u v : X) :
    ‖lower p 2 (mulX p u v)‖ ≤ cost p 0*‖u‖*‖lower p 2 v‖ := by
  rw [Dual.mul_eq hl]
  exact Dual.product_bound hl (sob_zero.mpr le_rfl) le_rfl v

lemma product_continuity (hl : 0 < p.L) {U V : ι → X}
    (hu : Tendsto U l₀ (𝓝 u)) (hv : Tendsto (fun i => lower p 2 (V i)) l₀ (𝓝 (lower p 2 v))) :
    Tendsto (fun i => lower p 2 (mulX p (U i) (V i))) l₀ (𝓝 (lower p 2 (mulX p u v))) := by
  have ht : Tendsto (fun i => cost p 0*‖U i-u‖*‖lower p 2 (V i)‖ +
      cost p 0*‖u‖*‖lower p 2 (V i)-lower p 2 v‖) l₀ (𝓝 0) := by
    simpa using (((tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul (cost p 0)).mul
      hv.norm).add ((tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul (cost p 0*‖u‖))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht
  have he : mulX p (U i) (V i) - mulX p u v =
      mulX p (U i-u) (V i) + mulX p u (V i-v) := by
    simp only [← mulXCLM_apply p hl,map_sub,sub_apply]
    abel
  rw [← map_sub,he,map_add,← map_sub]
  exact (norm_add_le _ _).trans (add_le_add (weak_multiply hl _ _) (weak_multiply hl _ _))

def weighted (p : Model) (n j : ℕ) (s : ℝ) (u : X) :=
  lower p 2 (Q (mulX p u (square p n j s)))

lemma weighted_bound (hl : 0 < p.L) (hn : 0 < n) (hj : 0 < j) (hs : 0 ≤ s) (hu : ‖u‖ ≤ A) :
    ‖weighted p n j s u‖ ≤ Real.exp (-2*s) * (4*cost p 0*A) := by
  have hp := cost_pos p 0
  rw [weighted,lower_Q]
  exact (norm_Q_le _).trans ((weak_multiply hl _ _).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left hu hp.le)
      ((Correction.lower_antitone p (by decide : 1 ≤ 2) _).trans (square_bound hl hn hj hs))
      (norm_nonneg _) (mul_nonneg hp.le ((norm_nonneg _).trans hu))).trans_eq (by ring)))

lemma weighted_limit (hl : 0 < p.L) (hj : 0 < j) (hn : Tendsto N atTop atTop)
    (hu : Tendsto uₙ atTop (𝓝 u)) (s : ℝ) :
    Tendsto (fun i => weighted p (N i) j s (uₙ i)) atTop
      (𝓝 (lower p 2 (mix hl j (Real.exp (-2*s) • u)))) := by
  have hsq : Tendsto (fun i => lower p 2 (square p (N i) j s)) atTop
      (𝓝 (lower p 2 (Real.exp (-2*s) • pattern p j))) := by
    rw [map_smul]
    exact (square_limit hl hj s).comp hn
  have ht := (QCLM.continuous.tendsto _).comp (product_continuity hl hu hsq)
  simp only [Function.comp_def,QCLM_eq_Q,← lower_Q] at ht
  rw [mulX_comm p u] at ht
  rw [mix_apply]
  simpa only [weighted,← mulXCLM_apply p hl,map_smul,smul_apply] using ht

end FoldExit.Packets
