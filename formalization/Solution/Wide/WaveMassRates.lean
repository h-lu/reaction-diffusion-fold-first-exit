module

public import Solution.Wide.AllScales

public section

/-! # Vanishing mass and relative rate for a pair of modes -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wide
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
open FoldExit.Span FoldExit.Shift FoldExit.Match FoldExit.Sensitivity FoldExit.Relaxation
variable {W : Sensitivity.Domain ip B m} {H : ℕ} {N φ ψ : ℕ → ℕ} {ys : ℕ → Input} {e g ξ μ₀ : ℕ → ℝ}
variable {lam : Option ℝ} {hl : 0 < p.L} {F₀ : ℕ → Input → Exit} {τ E' : ℝ} {A₀ : Airy} {a₀ b₀ : Exit}

lemma wave_rates (hl : 0 < p.L) (hH : 0 < H) (ha : 0 < a) (hn : Tendsto N atTop atTop) :
    Tendsto (massSeq p H N a) atTop (𝓝[>] 0) ∧
    Tendsto (fun i => massSeq p H N a i*μ p (N i)) atTop (𝓝 0) := by
  have hμ := (Curvature.frequency_limit hl).comp hn
  have hq : Tendsto (fun i => q p (N i)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) hμ
  have ht := ((tendsto_pow_atTop (α:=ℝ) hH.ne').comp hq).const_div_atTop (a^2)
  have hp := hn.eventually (eventually_gt_atTop 0)
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨(ht.div_atTop hμ).congr' ?_,
      hp.mono fun _ hi => Separation.mass_pos hl hi ha H⟩
    exact Eventually.of_forall fun i => (Separation.mass_formula p H (N i) a).symm
  refine ht.congr' (hp.mono fun i hi => ?_)
  change a^2/q p (N i)^H = Separation.mass p H (N i) a * μ p (N i)
  rw [Separation.mass_formula,div_mul_cancel₀ _ (mu_pos hl hi).ne']

end FoldExit.Wide
