module

public import Solution.Profiles.AdjointData

public section

/-! # Transfer of both terminal traces by strong continuity -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Profiles

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary FoldExit.Homogeneous FoldExit.Curvature FoldExit.Density
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X} {u' v' w' z' : X}

open FoldExit.Boundary FoldExit.ArcTest
variable {q₀ : Plane} {u₀ v₀ : ℝ} {ψ₀ : ℝ → ℝ}


lemma coefficient_limit (hv : RegularInput h v) (ht : Tendsto vs l (𝓝 v)) (hf : regularOn φ h.R) :
    Tendsto (fun i => coefficient p m φ (down p (vs i))) l
      (𝓝 (coefficient p m φ (down p v))) := by
  have hd : Tendsto (fun i => down p (vs i)) l (𝓝 (down p v)) := by
    simpa only [Function.comp_def,downCLM_eq_down] using ((downCLM p h.hh).continuous.tendsto _).comp ht
  exact react_tendsto ip.rp.fc.fb.hL (hf.partial (1,0,0)) (range_at_rest h hv.mem)
    tendsto_const_nhds (hv.root.continuousAt.tendsto.comp hd) hd

lemma adjoint_limit (hw : B.δ < W.radius) (hv : RegularInput h v) (ht : Tendsto vs l (𝓝 v))
    (hi : ∀ᶠ i in l, RegularInput h (vs i) ∧ Sob p 2 (gradient p B m (down p (vs i))) C) :
    let hl := ip.rp.fc.fb.hL
    Tendsto (fun i => propagated hl B m (down p (vs i))) l (𝓝 (propagated hl B m (down p v))) ∧
    Tendsto (fun i => forcing hl B m (down p (vs i))) l (𝓝 (forcing hl B m (down p v))) := by
  intro hl
  have hg := density_continuous h hw ht hv.mem hv.density
    (hi.mono fun _ hi => ⟨hi.1.mem,hi.1.density,hi.2⟩)
  have hc := coefficient_limit hv ht h.W.region.fast
  have hf := product_limit hl (coefficient_limit hv ht h.W.region.slow) hg
  exact resolvent_limit (zs:=fun i => propagated hl B m (down p (vs i))) hl h.W.slope
    hc hf hv.equation (hi.mono fun _ hi => ⟨hi.1.control,hi.1.equation⟩)

lemma stopped_limit [l.NeBot] (hw : B.δ < W.radius) (hv : RegularInput h v)
    (ht : Tendsto vs l (𝓝 v)) (hx : t ∈ domK p)
    (hi : ∀ᶠ i in l, RegularInput h (vs i) ∧ Sob p 2 (gradient p B m (down p (vs i))) C ∧
      stopped ip.rp.fc.fb.hL B m (down p (vs i)) t) :
    stopped ip.rp.fc.fb.hL B m (down p v) t := by
  have hl := ip.rp.fc.fb.hL
  obtain ⟨hu,hd⟩ := adjoint_limit hw hv ht (hi.mono fun _ h => ⟨h.1,h.2.1⟩)
  have h₁ := (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul (embedding p)
  have h₂ := ((tendsto_iff_norm_sub_tendsto_zero.mp hd).const_mul (embedding p)).mul_const p.L
  rw [mul_zero] at h₁
  rw [mul_zero,zero_mul] at h₂
  constructor
  · have he : Tendsto (fun i => value p (propagated hl B m (down p (vs i))) t) l
        (𝓝 (value p (propagated hl B m (down p v)) t)) := tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun i =>
        by rw [Real.norm_eq_abs]; exact value_estimate hl _ _ t) h₁)
    exact tendsto_nhds_unique he (tendsto_const_nhds.congr' (hi.mono fun _ h => h.2.2.1.symm))
  · have he : Tendsto (fun i => flux p (propagated hl B m (down p (vs i))) t) l
        (𝓝 (flux p (propagated hl B m (down p v)) t)) := tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hi.mono fun i h =>
        by rw [Real.norm_eq_abs]; exact flux_estimate hl h.1.equation hv.equation hx) h₂)
    exact tendsto_nhds_unique he (tendsto_const_nhds.congr' (hi.mono fun _ h => h.2.2.2.symm))

end FoldExit.Profiles
