module

public import Solution.Packets.RecoverStrong

public section

/-! # Sampling the actual fast background in the initial layer -/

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

lemma fast_error_limit (ip : IncomingParams p) (γ L : ℝ) {t : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (ht : Tendsto (fun i => e i*t i) atTop (𝓝 0)) :
    Tendsto (fun i => fastLayerError ip γ L (e i) (t i)) atTop (𝓝 0) := by
  have hs := (ht.sqrt.mul_const ip.R_inc).add (ht.mul_const (slowSize ip))
  simpa [fastLayerError,slowLayerError] using
    (((he.const_mul ip.C_Fe).add (hs.const_mul L)).const_mul 2).div_const γ

lemma sample_fast (J : Upper.Context h) (hx : (flat a,v) ∈ ball p B) (hs : smooth p v)
    {t : ℕ → ℝ} (he : Tendsto e atTop (𝓝[>] 0)) (hp : ∀ᶠ i in atTop, 0 < t i)
    (ht : Tendsto (fun i => e i*t i) atTop (𝓝 0))
    (hf : Tendsto (fun i => chilled p (m.graph 0) a (down p v) (t i)) atTop (𝓝 u)) :
    Tendsto (fun i => (m.run 0 (e i) (flat a,v)).u (t i)) atTop (𝓝 u) := by
  let A := J.box.layer
  have hl := ip.rp.fc.fb.hL
  have hc := cooling hl h hx
  have hz : frozen p 0 (m.graph 0) (down p (flat a)) (down p v)
      (chilled p (m.graph 0) a (down p v)) := by rw [down_flat h.hh]; exact hc.path
  have hev := he.eventually (Ioo_mem_nhdsGT (lt_min A.window.hE A.scale.hd))
  have hT := ht.eventually (gt_mem_nhds A.scale.hd)
  obtain ⟨C,hc',hC⟩ := smooth_trajectories h hx (regular_pair h.hh hs a) 1
  refine recover_strong (p:=p) (k:=1) hc' ?_ ?_
  · filter_upwards [hev,hT,hp] with i hi hti hpi
    have he' : e i ∈ Ioo 0 E := ⟨hi.1,(lt_min_iff.mp hi.2).1⟩
    exact (hC 0 _ he' _ ⟨hpi.le,(A.window.entry 0 _ hx _ he').layer_time A.scale
      (lt_min_iff.mp hi.2).2 (le_of_lt hti)⟩).fields.fast
  have h₁ := ((lower p 1).continuous.tendsto _).comp hf
  have h₂ : Tendsto (fun i => lower p 1 ((m.run 0 (e i) (flat a,v)).u (t i)) -
      lower p 1 (chilled p (m.graph 0) a (down p v) (t i))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (fast_error_limit ip A.γ A.L (tendsto_nhdsWithin_iff.mp he).1 ht)
    filter_upwards [hev,hT,hp] with i hi hti hpi
    have he' : e i ∈ Ioo 0 E := ⟨hi.1,(lt_min_iff.mp hi.2).1⟩
    rw [← map_sub,lower_one,coefficients_norm]
    exact (A.window.memory_comparison A.scale h.hh A.damping A.fast A.slow hx hz he'
      (lt_min_iff.mp hi.2).2 hpi (le_of_lt hti) _ (right_mem_Icc.mpr hpi.le)).2.1
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using h₂.add h₁

end FoldExit.Packets
