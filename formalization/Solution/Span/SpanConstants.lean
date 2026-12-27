module

public import Solution.Span.VelocityGrowth

@[expose] public section

/-! # Uniform geometry and velocity estimates on both full orbits -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Span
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
  {u v w z u₀ v₀ u' v' : X} {U V f g : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}

structure Bounds (h : Setup ip B m E b θ I) (a : ℝ) where
  op : OperatorWindow ip
  K : ℝ
  C : ℝ
  L : ℝ
  Y : ℝ
  level : a ∈ Ioc (0:ℝ) 1
  surface : SurfaceBounds ip.rp.fc K
  rates : VelocityBounds ip.rp.fc C
  hl : 0 < L
  velocity : velocities h a L
  one : 1 ≤ Y
  width : tubeCost h.S a + 0 ≤ Y
  speed : op.V*(1+a⁻¹) ≤ Y

lemma bounds_exists (J : Upper.Context h) (ha : a ∈ Ioc (0:ℝ) 1) : Nonempty (Bounds h a) := by
  obtain ⟨K,hK⟩ := surface_bounds ip.rp.fc
  obtain ⟨C,hC⟩ := velocity_bounds ip.rp.fc
  obtain ⟨L,hL,hV⟩ := velocity_growth h ha
  exact ⟨⟨J.op,K,C,L,max 1 (max (tubeCost h.S a+0) (J.op.V*(1+a⁻¹))),
    ha,hK,hC,hL,hV,le_max_left _ _,le_max_of_le_right (le_max_left _ _),
    le_max_of_le_right (le_max_right _ _)⟩⟩

def ReadyAt (B₀ : Bounds h a) (ε : ℝ) := ε < B₀.op.E ∧ ε < ip.R_inc ∧ ε < a/2

lemma Bounds.eventually (B₀ : Bounds h a) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ReadyAt B₀ ε := by
  filter_upwards [Ioo_mem_nhdsGT B₀.op.hE,Ioo_mem_nhdsGT ip.hR_inc_pos,
    Ioo_mem_nhdsGT (half_pos B₀.level.1)] with _ h₁ h₂ h₃
  exact ⟨h₁.2,h₂.2,h₃.2⟩

lemma Visit.geometry (P : Visit h a ε r t) {B₀ : Bounds h a} (he : ReadyAt B₀ ε) :
    Shadow ip ε (r.u t) (r.v t) B₀.Y := by
  obtain ⟨_,X⟩ := P.equation
  exact entry_shadow X he.2.1 B₀.level.1 P.clock P.late B₀.one B₀.width
    (by simp [refU,chart])

lemma Visit.motion (P : Visit h a ε r t) {B₀ : Bounds h a} (he : ReadyAt B₀ ε) :
    Nonempty (Motion p 0 ε r t B₀.Y) := by
  obtain ⟨_,X⟩ := P.equation
  have ht : 2 ≤ t := le_of_mul_le_mul_left
    (le_trans (by linarith only [he.2.2] : ε*2 ≤ a) P.late) P.param.1
  exact entry_motion X B₀.op he.1 ⟨by linarith only [ht],P.clock.2⟩ ht B₀.level.1 P.late B₀.speed

lemma offset_deriv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {u : ℝ → W} {v : W}
    (hd : HasDerivWithinAt u v (Iic (t+δ)) (t+δ)) :
    HasDerivWithinAt (fun t => u (t+δ)) v (Iic t) t := by
  have hg : HasDerivWithinAt (fun z => z+δ) 1 (Iic t) t :=
    ((hasDerivAt_id' t).add_const δ).hasDerivWithinAt
  have hi : MapsTo (fun z => z+δ) (Iic t) (Iic (t+δ)) := fun _ hz => add_le_add_left hz δ
  simpa only [one_smul,Function.comp_def] using hd.scomp t hg hi

end FoldExit.Span
