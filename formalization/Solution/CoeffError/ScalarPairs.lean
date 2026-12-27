module

public import Solution.CoeffError.VectorPairs

public section

/-! # Rank comparison of the normal form coefficients and the drift functional -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.CoeffError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.Recovery
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
variable {h : Setup ip B m E b θ I}

lemma sample_positive (h : Setup ip B m E b θ I) (hu : UniformPath ip B.b M)
    (n : ℕ) (hx : x ∈ ball p B) :
    let g := buildChart ip.rp.fc n
    let z := contact p n m x
    1/4 ≤ κ p n g z ∧ 3/8 ≤ ν p n g z := by
  have he := h.H.entry n x hx (E/2) ⟨half_pos h.H.hE,half_lt_self h.H.hE⟩
  exact ⟨by linarith only [he.tube.k],(hu.near he.red).1.1⟩

lemma sample_mean (h : Setup ip B m E b θ I) (l : ℕ) :
    paired Sample.scale (fun i : Sample h l => κ p i.n (buildChart ip.rp.fc i.n) i.z)
      (fun i => κ p 0 (buildChart ip.rp.fc 0) i.z') ∧
    paired Sample.scale (fun i : Sample h l => cubic p i.n (buildChart ip.rp.fc i.n) i.z)
      (fun i => cubic p 0 (buildChart ip.rp.fc 0) i.z') := by
  have hb := extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp
  have hp := precise_three (extended_comparison ip.rp.fc.fb.hL ip.rp.fc.fb.gp) hb
  have h₂ := (sample_inputs h l).value (sample_floor h l) (by decide : 0 < 2)
    hb.vary_step.vary_step (variation_bound hb.vary_step) hp.2.1
  have h₃ := (sample_inputs h l).value (sample_floor h l) (by decide : 0 < 1)
    hb.vary_step.vary_step.vary_step (variation_bound hb.vary_step.vary_step) hp.2.2
  exact ⟨(h₂.scale 2).congr (fun i => (velocity_variations i.left.domain).1.symm)
    (fun i => (velocity_variations i.right.domain).1.symm),
    (h₃.scale 6).congr (fun i => (velocity_variations i.left.domain).2.symm)
      (fun i => (velocity_variations i.right.domain).2.symm)⟩

lemma sample_Av {u v : Sample h l → X} (hd : paired Sample.scale u v)
    (hv : regularFamily p v) :
    paired Sample.scale (fun i : Sample h l => Av p i.n (buildChart ip.rp.fc i.n) i.z (u i))
      (fun i => Av p 0 (buildChart ip.rp.fc 0) i.z' (v i)) := by
  have hp := (sample_inputs h l).along (sample_floor h l)
    (extended_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp)
    (extended_comparison ip.rp.fc.fb.hL ip.rp.fc.fb.gp) hd hv
  exact hp.congr (fun i => (velocity_direction i.left.domain _).symm)
    (fun i => (velocity_direction i.right.domain _).symm)

lemma sample_constants (h : Setup ip B m E b θ I) (hu : UniformPath ip B.b M) (l : ℕ) :
    positivePair Sample.scale (fun i : Sample h l => κ p i.n (buildChart ip.rp.fc i.n) i.z)
      (fun i => κ p 0 (buildChart ip.rp.fc 0) i.z') ∧
    positivePair Sample.scale (fun i : Sample h l => ν p i.n (buildChart ip.rp.fc i.n) i.z)
      (fun i => ν p 0 (buildChart ip.rp.fc 0) i.z') := by
  obtain ⟨hd,hv⟩ := sample_velocities h l
  have hh := sample_Av hd hv
  refine ⟨⟨(sample_mean h l).1,1/4,by norm_num,?_⟩,⟨hh,3/8,by norm_num,?_⟩⟩
  · exact fun i => ⟨(sample_positive h hu i.n i.member.2).1,(sample_positive h hu 0 i.member.2).1⟩
  exact fun i => ⟨(sample_positive h hu i.n i.member.2).2,(sample_positive h hu 0 i.member.2).2⟩

end FoldExit.CoeffError
