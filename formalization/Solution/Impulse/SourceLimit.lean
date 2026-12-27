module

public import Solution.Impulse.SourceContinuity

public section

/-! # Integrated error divided by the energy of a pair -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Impulse
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}

theorem error_vanish {y : ℕ → Input} {T : ℕ → ℝ}
    (hp : ∀ᶠ i in atTop, Perturbation h x (y i) (e i) (T i) false H (N i) j α)
    (hn : Tendsto N atTop atTop) (ha : 0 < α) :
    Tendsto (fun i => mass (e i) (T i) (pointError p m x (y i) (e i)) /
      Separation.mass p H (N i) α) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := gain_exists
  have hl := ip.rp.fc.fb.hL
  have hq : Tendsto (q p) atTop atTop := tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_left zero_le_one) (Curvature.frequency_limit hl)
  have ht : Tendsto (fun i => errorConstant h K / Real.sqrt (q p (N i))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (hq.comp hn))
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [hp,hn.eventually (eventually_gt_atTop 0)] with i hi hni
    exact div_nonneg (mass_nn hi.param.1.le hi.time (point_majorant hi.toMotion))
      (mass_pos hl hni ha H).le
  filter_upwards [hp,hn.eventually (eventually_gt_atTop 0)] with i hi hni
  exact (div_le_iff₀ (mass_pos hl hni ha H)).mpr (error_mass hi hK)

end FoldExit.Impulse
