module

public import Solution.Analytic.ValueTransfer

public section

/-! # Uniform normal form coefficients with analytic decay -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
variable {Y Y' W : ℝ × X} {F₀ : ℝ × X → ℝ} {ρ : ℝ}
open FoldExit.CoeffError

lemma Rates.coefficients (H : Rates h N) :
    positivePair Test.scale (fun i : Test h N => κ p i.n (buildChart ip.rp.fc i.n) i.z)
        (fun i => κ p 0 (buildChart ip.rp.fc 0) i.z') ∧
    positivePair Test.scale (fun i : Test h N => ν p i.n (buildChart ip.rp.fc i.n) i.z)
        (fun i => ν p 0 (buildChart ip.rp.fc 0) i.z') ∧
    paired Test.scale (fun i : Test h N => cubic p i.n (buildChart ip.rp.fc i.n) i.z)
        (fun i => cubic p 0 (buildChart ip.rp.fc 0) i.z') := by
  obtain ⟨K,hK,hp⟩ := H.win.jets
  have hb := extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  have h₂ := values (N := Test.n) H.inputs (by decide : 0 < 2)
    hb.vary_step.vary_step (variation_bound hb.vary_step) hK (fun i => (hp i.n i.x i.member).second)
  have h₃ := values (N := Test.n) H.inputs (by decide : 0 < 1)
    hb.vary_step.vary_step.vary_step (variation_bound hb.vary_step.vary_step) hK
      (fun i => (hp i.n i.x i.member).third)
  have hv := directions (N := Test.n) H.inputs hb H.velocities hK
    (fun i => (hp i.n i.x i.member).slow)
  have hu := H.win.ctx.box.path
  refine ⟨⟨(h₂.scale 2).congr (fun i => (velocity_variations i.domain.1).1.symm)
      (fun i => (velocity_variations i.domain.2).1.symm),1/4,by norm_num,?_⟩,
    ⟨hv.congr (fun i => (velocity_direction i.domain.1 _).symm)
      (fun i => (velocity_direction i.domain.2 _).symm),3/8,by norm_num,?_⟩,
    (h₃.scale 6).congr (fun i => (velocity_variations i.domain.1).2.symm)
      (fun i => (velocity_variations i.domain.2).2.symm)⟩
  · exact fun i => ⟨(sample_positive h hu i.n i.member).1,(sample_positive h hu 0 i.member).1⟩
  exact fun i => ⟨(sample_positive h hu i.n i.member).2,(sample_positive h hu 0 i.member).2⟩

lemma Rates.observation (H : Rates h N) :
    paired Test.scale (fun i : Test h N => sectionD (buildChart ip.rp.fc i.n) i.z B i.z.V)
      (fun i => sectionD (buildChart ip.rp.fc 0) i.z' B i.z'.V) := by
  obtain ⟨K,hK,hp⟩ := H.win.jets
  have hv := directions (N := Test.n) (H.inputs.shift B.ρ)
    (surface_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp) H.velocities hK
    (fun i => (hp i.n i.x i.member).direction)
  exact hv.congr (fun i => (section_direction i.domain.1 B _).symm)
    (fun i => (section_direction i.domain.2 B _).symm)

end FoldExit.Analytic
