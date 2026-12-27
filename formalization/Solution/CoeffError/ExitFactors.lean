module

public import Solution.CoeffError.ScalarPairs

public section

/-! # Delay, logarithmic factors and the derivative at the prescribed section -/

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

lemma sample_section {u v : Sample h l → X} (hd : paired Sample.scale u v)
    (hv : regularFamily p v) :
    paired Sample.scale (fun i : Sample h l => sectionD (buildChart ip.rp.fc i.n) i.z B (u i))
      (fun i => sectionD (buildChart ip.rp.fc 0) i.z' B (v i)) := by
  have hp := ((sample_inputs h l).shift B.ρ).along (sample_floor h l)
    (surface_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp)
    (surface_comparison ip.rp.fc.fb.hL ip.rp.fc.fb.gp) hd hv
  exact hp.congr (fun i => (section_direction i.left.domain B _).symm)
    (fun i => (section_direction i.right.domain B _).symm)

lemma sample_delay (h : Setup ip B m E b θ I) (hu : UniformPath ip B.b M) (l : ℕ) (A : Airy) :
    paired Sample.scale (fun i : Sample h l => delay p i.n (buildChart ip.rp.fc i.n) i.z A)
      (fun i => delay p 0 (buildChart ip.rp.fc 0) i.z' A) := by
  obtain ⟨hk,hn⟩ := sample_constants h hu l
  exact (paired.constant hk.bounds.nn A.ζ).div (hk.mul hn).root

lemma sample_J (h : Setup ip B m E b θ I) (hu : UniformPath ip B.b M)
    (H : OperatorWindow ip) (l : ℕ) :
    paired Sample.scale (fun i : Sample h l => J p i.n (buildChart ip.rp.fc i.n) i.z)
      (fun i => J p 0 (buildChart ip.rp.fc 0) i.z') := by
  obtain ⟨hk,hn⟩ := sample_constants h hu l
  obtain ⟨hd,hv⟩ := sample_slope h H l
  have ht := (positivePair.constant hk.bounds.nn (two_pos (α := ℝ))).mul hk
  exact ((sample_Av hd hv).div (ht.mul hn)).sub ((sample_mean h l).2.div hk.square)

lemma sample_Y (h : Setup ip B m E b θ I) (hu : UniformPath ip B.b M)
    (H : OperatorWindow ip) (l : ℕ) :
    paired Sample.scale (fun i : Sample h l => Y p i.n (buildChart ip.rp.fc i.n) i.z)
      (fun i => Y p 0 (buildChart ip.rp.fc 0) i.z') ∧
    regularFamily p (fun i : Sample h l => Y p 0 (buildChart ip.rp.fc 0) i.z') := by
  obtain ⟨hk,_⟩ := sample_constants h hu l
  obtain ⟨hd,hv⟩ := sample_slope h H l
  obtain ⟨hb,hw⟩ := sample_velocities h l
  have ht := ((positivePair.constant hk.bounds.nn (two_pos (α := ℝ))).mul hk).inv
  have hJ := sample_J h hu H l
  exact ⟨(hJ.smul hb).add (ht.smul hd),(hw.smul hJ).add (hv.smul ht)⟩

end FoldExit.CoeffError
