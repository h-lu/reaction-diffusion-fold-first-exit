module

public import Solution.Principal.EffectiveDirection

@[expose] public section

/-! # Integrated weak replacement of a squared pair by its low spatial pattern -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Principal
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.LocalFlow FoldExit.Tails FoldExit.Dual FoldExit.Leakage
open FoldExit.Span FoldExit.Shift FoldExit.Sensitivity FoldExit.Injection
open FoldExit.Deep FoldExit.Kick FoldExit.Kernel FoldExit.Convolution MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {W : Sensitivity.Domain ip B m} {r : Run}
  {u v w z u₀ v₀ : X} {U V f g : ℝ → X} {R S : ℝ → ℝ}
  {e l h₁ : ℕ → ℝ} {ys : ℕ → Input} {N : ℕ → ℕ} {fast : Bool}
  {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X}
  {P₁ P₂ : ℕ → ℝ → X →L[ℝ] X}
variable {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}
variable {hl : 0 < p.L}
open FoldExit.Coupling FoldExit.FirstVariation FoldExit.SmoothInput
variable {φ : Reaction} {lam : Option ℝ} {r₀ : ℝ} {ts : ℕ → ℝ}
variable {φ₀ : ℕ → ℕ}
open FoldExit.Background
variable {ψ : Reaction} {Z : X →L[ℝ] X}

def offset (p : Model) (n j : ℕ) (s : ℝ) :=
  Packets.square p n j s - Real.exp (-2*s) • Sampling.pattern p j

def loss (p : Model) (n j : ℕ) (s : ℝ) := ‖lower p 2 (offset p n j s)‖

lemma loss_cont (hl : 0 < p.L) (n j : ℕ) : Continuous (loss p n j) := by
  have hs := Packets.square_continuous hl n j
  unfold loss offset
  fun_prop

lemma loss_bound (hl : 0 < p.L) (hn : 0 < n) (hj : 0 < j) (hs : 0 ≤ s) :
    loss p n j s ≤ Real.exp (-2*s) * (4 + ‖lower p 2 (Sampling.pattern p j)‖) := by
  rw [loss,offset,map_sub,map_smul,mul_add,mul_comm _ 4]
  refine (norm_sub_le _ _).trans (add_le_add
    ((Correction.lower_antitone p (by decide : 1 ≤ 2) _).trans (Packets.square_bound hl hn hj hs)) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

lemma loss_lim (hl : 0 < p.L) (hj : 0 < j) (hn : Tendsto N atTop atTop) (s : ℝ) :
    Tendsto (fun i => loss p (N i) j s) atTop (𝓝 0) := by
  simp only [loss,offset,map_sub,map_smul]
  exact tendsto_iff_norm_sub_tendsto_zero.mp ((Packets.square_limit hl hj s).comp hn)

lemma loss_int (hl : 0 < p.L) (hn : 0 < n) (hj : 0 < j) :
    IntegrableOn (loss p n j) (Ici 0) :=
  (Sampling.exp_envelope (4 + ‖lower p 2 (Sampling.pattern p j)‖)).mono'
    ((loss_cont hl n j).continuousOn.aestronglyMeasurable measurableSet_Ici)
    ((ae_restrict_mem measurableSet_Ici).mono fun s hs => by
      rw [Real.norm_of_nonneg (show 0 ≤ loss p n j s from norm_nonneg _)]
      exact loss_bound hl hn hj hs)

lemma integral_loss (hl : 0 < p.L) (hj : 0 < j) (hn : Tendsto N atTop atTop) :
    Tendsto (fun i => ∫ s in Ici (0:ℝ), loss p (N i) j s) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => ∫ s in Ici (0:ℝ), loss p (N i) j s) atTop
      (𝓝 (∫ _ in Ici (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => Real.exp (-2*s) * (4 + ‖lower p 2 (Sampling.pattern p j)‖)) ?_
      ?_ (Sampling.exp_envelope _) (Eventually.of_forall (loss_lim hl hj hn))
    · exact Eventually.of_forall fun i =>
        (loss_cont hl _ _).continuousOn.aestronglyMeasurable measurableSet_Ici
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    rw [Real.norm_of_nonneg (show 0 ≤ loss p (N i) j s from norm_nonneg _)]
    exact loss_bound hl hi hj hs
  rwa [integral_zero] at ht

end FoldExit.Principal
