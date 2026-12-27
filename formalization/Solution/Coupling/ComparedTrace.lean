module

public import Solution.Coupling.ControlledChord

public section

/-! # Convergence of the weak slow field from the comparison bounds -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Coupling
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
variable {P : Layer p} {layers : ℕ → Layer p} {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}

lemma Comparison.point (H : Comparison h x ys e h₁ k L τ w layers tr err) (hs : s ∈ Ioc 0 τ) :
    Tendsto (fun i => lower p k ((tr i).errV m x (ys i) (h₁ i) (s/e i))) atTop (𝓝 0) := by
  obtain ⟨n,hn,hb⟩ := H.small
  have ht := ((H.captured.point s hs).add (H.slow.add H.source)).add
    ((H.vanish (Deep.gain p n k (dissipation p B.b))).const_mul L)
  simp only [add_zero,mul_zero] at ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [H.bounds] with i hi
  have he := hi.live.param.1
  exact hi.point hn (by rw [mul_div_cancel₀ _ he.ne']; exact hb)
    ⟨(div_pos hs.1 he).le,div_le_div_of_nonneg_right hs.2 he.le⟩

theorem Comparison.snapshot (H : Comparison h x ys e h₁ k L τ w layers tr err)
    (hs : s ∈ Ioc 0 τ) (hv : Tendsto (fun i => (tr i).η (s/e i)) atTop (𝓝 v)) :
    Tendsto (fun i => lower p k (Probe.snapshot m x ys e h₁ s i)) atTop (𝓝 (lower p k v)) := by
  have ht := (H.point hs).add (((lower p k).continuous.tendsto v).comp hv)
  simpa only [Function.comp_def,Trial.errV,map_sub,sub_add_cancel,zero_add,
    Probe.snapshot,RegularArc.regV,normV,vx,Pi.zero_apply,add_zero,Injection.dv,
    errV,proj_zero,reference,Shift.perturbed] using ht

end FoldExit.Coupling
