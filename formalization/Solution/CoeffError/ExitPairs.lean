module

public import Solution.CoeffError.ExitFactors

public section

/-! # All three components of the leading, delay and logarithmic observations -/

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

lemma sample_base (h : Setup ip B m E b θ I) (l : ℕ) :
    paired Sample.scale (fun i : Sample h l => FoldExit.base i.n B m (down p i.x.2))
      (fun i => FoldExit.base 0 B m (down p i.x.2)) := by
  have hb := ((sample_inputs h l).shift B.ρ).value (sample_floor h l) (by decide : 0 < 4)
    (surface_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp)
    (fast_bound ip.rp.fc.fb.hL ip.rp.fc.fb.gp)
    (surface_comparison ip.rp.fc.fb.hL ip.rp.fc.fb.gp)
  apply ((sample_times h l).pair ((sample_fields h l).pair hb)).congr
  · intro i
    unfold FoldExit.base
    rw [h.H.graph]
    rfl
  intro i
  unfold FoldExit.base
  rw [h.H.graph]
  rfl

lemma sample_second (h : Setup ip B m E b θ I) (hu : UniformPath ip B.b M) (l : ℕ) (A : Airy) :
    paired Sample.scale (fun i : Sample h l => second p i.n (m.graph i.n) i.z B A)
      (fun i => second p 0 (m.graph 0) i.z' B A) := by
  obtain ⟨hd,hv⟩ := sample_velocities h l
  have hh := (sample_delay h hu l A).smul ((paired.constant hd.nn (1:ℝ)).pair
    (hd.pair (sample_section hd hv)))
  rw [h.H.graph]
  exact hh

lemma sample_log (h : Setup ip B m E b θ I) (hu : UniformPath ip B.b M)
    (H : OperatorWindow ip) (l : ℕ) :
    paired Sample.scale (fun i : Sample h l => logTerm p i.n (m.graph i.n) i.z B)
      (fun i => logTerm p 0 (m.graph 0) i.z' B) := by
  obtain ⟨hd,hv⟩ := sample_Y h hu H l
  rw [h.H.graph]
  exact (sample_J h hu H l).pair (hd.pair (sample_section hd hv))

lemma sample_distance {f g : Sample h l → Exit} (hf : paired Sample.scale f g) :
    ∃ C > (0:ℝ), ∀ i, size (f i-g i) ≤ C*i.scale := by
  obtain ⟨C,hc,hb⟩ := hf
  refine ⟨3*C,by positivity,fun i => (Estimate.le_norm _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i).2.2 (by norm_num)

end FoldExit.CoeffError
