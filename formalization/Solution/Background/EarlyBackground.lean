module

public import Solution.Background.TranslatedField

public section

/-! # Strong convergence of both fields inside the initial time layer -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Background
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

lemma recover {a b : ℕ → X} {z : ℕ → ℝ} (hC : 0 < C)
    (ha : ∀ᶠ i in atTop, Sob p 1 (a i) C) (hb : Tendsto b atTop (𝓝 u))
    (hz : Tendsto z atTop (𝓝 0)) (hs : ∀ᶠ i in atTop, spatial p 0 (a i - b i) ≤ z i) :
    Tendsto a atTop (𝓝 u) := by
  apply Packets.recover_strong hC ha
  have h₁ := ((lower p 1).continuous.tendsto _).comp hb
  have h₂ : Tendsto (fun i => lower p 1 (a i) - lower p 1 (b i)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [hs] with i hi
    rw [← map_sub,lower_one,coefficients_norm]
    exact hi
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using h₂.add h₁

lemma early (J : Upper.Context h) (hx : x ∈ ball p B) (hs : regularData p x)
    (he : Tendsto e atTop (𝓝[>] 0)) (hp : ∀ᶠ i in atTop, 0 < ts i)
    (ht : Tendsto (fun i => e i*ts i) atTop (𝓝 0))
    (hf : Tendsto (fun i => path p m x (ts i)) atTop (𝓝 u)) :
    Tendsto (fun i => (m.run 0 (e i) x).u (ts i)) atTop (𝓝 u) ∧
    Tendsto (fun i => (m.run 0 (e i) x).v (ts i)) atTop (𝓝 (down p x.2)) := by
  let A := J.box.layer
  have hz := (data h hx).solution
  have hev := he.eventually (Ioo_mem_nhdsGT (lt_min A.window.hE A.scale.hd))
  have hT := ht.eventually (gt_mem_nhds A.scale.hd)
  obtain ⟨C,hc,hC⟩ := smooth_trajectories h hx hs 1
  have hb : ∀ᶠ i in atTop, let r := m.run 0 (e i) x
      Fields p 1 (r.u (ts i)) (r.v (ts i)) C ∧
      spatial p 0 (r.v (ts i) - down p x.2) ≤ slowLayerError ip (e i) (ts i) ∧
      spatial p 0 (r.u (ts i) - path p m x (ts i)) ≤ fastLayerError ip A.γ A.L (e i) (ts i) := by
    filter_upwards [hev,hT,hp] with i hi hti hpi
    have he' : e i ∈ Ioo 0 E := ⟨hi.1,(lt_min_iff.mp hi.2).1⟩
    have hm := A.window.memory_comparison A.scale h.hh A.damping A.fast A.slow hx hz he'
      (lt_min_iff.mp hi.2).2 hpi (le_of_lt hti) _ (right_mem_Icc.mpr hpi.le)
    rw [proj_zero] at hm
    exact ⟨(hC 0 _ he' _ ⟨hpi.le,(A.window.entry 0 _ hx _ he').layer_time A.scale
      (lt_min_iff.mp hi.2).2 (le_of_lt hti)⟩).fields,hm.1,hm.2.1⟩
  have hs' : Tendsto (fun i => slowLayerError ip (e i) (ts i)) atTop (𝓝 0) := by
    simpa [slowLayerError] using (ht.sqrt.mul_const ip.R_inc).add (ht.mul_const (slowSize ip))
  exact ⟨recover hc (hb.mono fun _ hi => hi.1.fast) hf
    (Packets.fast_error_limit ip A.γ A.L (tendsto_nhdsWithin_iff.mp he).1 ht)
    (hb.mono fun _ hi => hi.2.2),
    recover hc (hb.mono fun _ hi => hi.1.slow) tendsto_const_nhds hs'
      (hb.mono fun _ hi => hi.2.1)⟩

end FoldExit.Background
