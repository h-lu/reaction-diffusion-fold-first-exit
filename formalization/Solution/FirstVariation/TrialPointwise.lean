module

public import Solution.FirstVariation.TrialEnvelope

public section

/-! # Pointwise cancellation after the fast initial layer -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.FirstVariation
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
open FoldExit.Coupling FoldExit.Relaxation FoldExit.Recovery FoldExit.Regularize
variable {φ : Reaction} {ξ η : X}
variable {L₀ : Linearized W v} {Ref : Guide L₀ τ w}

lemma columns_limit {u' v' ξ' η' : ℕ → X} (hR : Smoothing.Region ip δ)
    (hr : Range p δ C ε u v) (he : Tendsto e atTop (𝓝 ε))
    (hu : Tendsto u' atTop (𝓝 u)) (hv : Tendsto v' atTop (𝓝 v))
    (hξ : Tendsto ξ' atTop (𝓝 ξ)) (hη : Tendsto η' atTop (𝓝 η)) :
    Tendsto (fun i => (columns p (e i) (u' i) (v' i)).top ip.rp.fc.fb.hL (ξ' i) (η' i))
      atTop (𝓝 ((columns p ε u v).top ip.rp.fc.fb.hL ξ η)) ∧
    Tendsto (fun i => (columns p (e i) (u' i) (v' i)).bottom ip.rp.fc.fb.hL (ξ' i) (η' i))
      atTop (𝓝 ((columns p ε u v).bottom ip.rp.fc.fb.hL ξ η)) := by
  have hL := ip.rp.fc.fb.hL
  have ha {φ : Reaction} (hf : regularOn φ δ) := react_tendsto hL hf hr he hu hv
  have ha₁ := Relaxation.product_tendsto hL (ha (hR.fast.partial (1,0,0))) hξ
  have ha₂ := Relaxation.product_tendsto hL (ha (hR.fast.partial (0,1,0))) hη
  have ha₃ := Relaxation.product_tendsto hL (ha (hR.slow.partial (1,0,0))) hξ
  have ha₄ := Relaxation.product_tendsto hL (ha (hR.slow.partial (0,1,0))) hη
  simp only [Columns.top,Columns.first,Columns.second,Columns.bottom,Columns.third,
    Columns.fourth,ContinuousLinearMap.comp_apply,mulXCLM_apply]
  exact ⟨ha₁.add ha₂,((QCLM.continuous.tendsto _).comp ha₃).add
    ((QCLM.continuous.tendsto _).comp ha₄)⟩

lemma lower_distance {a b : ℕ → X} (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 u))
    (p : Model) (k : ℕ) : Tendsto (fun i => ‖lower p k (a i - b i)‖) atTop (𝓝 0) := by
  have h := (((lower p k).continuous.tendsto _).comp (ha.sub hb)).norm
  rw [sub_self,map_zero,norm_zero] at h
  exact h

lemma trial_point {R : Guide R₁ τ w}
    (P : ∀ᶠ i in atTop, Motion h x (ys i) (e i) (τ/e i))
    (he : Tendsto e atTop (𝓝[>] (0:ℝ))) (ht : τ ≤ θ)
    (hv : Member W (down p x.2)) (H : ∀ᶠ i in atTop, Lifted R (tr i))
    (k : ℕ) (s : ℝ) (hs : s ∈ Ioc 0 τ) :
    Tendsto (fun i => trialCost ip.rp.fc.fb.hL k (tr i) (m.run 0 (e i) x) (s/e i))
      atTop (𝓝 0) := by
  obtain ⟨hu,hv'⟩ := strip_limit P he hs (ht.trans h.time.2) W hv
  obtain ⟨hξ,hη,hf,hg⟩ := Lifted.limit H he hs
  have hs' : s ∈ Icc 0 (orbit m (down p x.2)).T := ⟨hs.1.le,
    (hs.2.trans (ht.trans h.time.2)).trans
      ((by linarith only [h.H.hb.1] : B.b/2 ≤ 3*B.b/4).trans hv.window.lo)⟩
  have hr := root_range h.W.region (hv.window.field s hs')
  obtain ⟨h₁,h₂⟩ := columns_limit h.W.region hr
    (he.mono_right nhdsWithin_le_nhds) hu hv' hξ hη
  rw [(R.fields s (Ioc_subset_Icc_self hs)).1] at hf
  rw [(R.fields s (Ioc_subset_Icc_self hs)).2] at hg
  have hh := (lower_distance h₁ hf p k).add (lower_distance h₂ hg p k)
  rw [add_zero] at hh
  exact hh

end FoldExit.FirstVariation
