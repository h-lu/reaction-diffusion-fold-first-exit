module

public import Solution.Coupling.SubtractColumns

@[expose] public section

/-! # Error budgets in the common negative norm -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Coupling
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
variable {P : Layer p} {layers : ℕ → Layer p} {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}
variable {H : Columns} {B₁ B₂ : ℝ → X →L[ℝ] X} {hl : 0 < p.L}

def trialCost (hl : 0 < p.L) (k : ℕ) (D : Trial p ε T w) (r : Run) (t : ℝ) :=
  ‖lower p k (missF hl D r t)‖ + ‖lower p k (missG hl D r t)‖

def bill (hl : 0 < p.L) (k : ℕ) (m : Family) (x y : Input) (ε σ : ℝ) (f g : ℝ → X) (t : ℝ) :=
  ‖lower p k (difference σ (remainF hl m x y ε) f t)‖ +
    ‖lower p k (difference σ (remainG hl m x y ε) g t)‖

lemma fast_cost (hc : Controlled p k γ L H) (hl : 0 < p.L) (u v w z : X) :
    ‖lower p k (H.top hl u v + w + z - (-γ) • u - mulX p (H.fu-flat (-γ)) u)‖ ≤
      L * ‖lower p k v‖ + (‖lower p k w‖ + ‖lower p k z‖) := by
  have hh : H.top hl u v + w + z - (-γ) • u - mulX p (H.fu-flat (-γ)) u =
      H.second hl v + (w + z) := by
    rw [Columns.top,← subtract_flat hl]
    abel
  rw [hh,map_add,map_add]
  exact (norm_add_le _ _).trans (add_le_add (product_estimate hl hc.fv v) (norm_add_le _ _))

lemma slow_cost (hc : Controlled p k γ L H) (hl : 0 < p.L) (u v w z : X) :
    ‖lower p k (H.bottom hl u v + w + z)‖ ≤
      L * (‖lower p k u‖ + ‖lower p k v‖) + (‖lower p k w‖ + ‖lower p k z‖) := by
  rw [add_assoc,map_add,map_add]
  exact (norm_add_le _ _).trans (add_le_add (hc.slow hl u v) (norm_add_le _ _))

lemma linear_cont (H : Motion h x y ε T) (hu : ContinuousOn U (Icc 0 T))
    (hv : ContinuousOn V (Icc 0 T)) :
    ContinuousOn (fun t => (actual p ε (m.run 0 ε x) t).top ip.rp.fc.fb.hL (U t) (V t)) (Icc 0 T) ∧
    ContinuousOn (fun t => (actual p ε (m.run 0 ε x) t).bottom ip.rp.fc.fb.hL (U t) (V t)) (Icc 0 T) := by
  have ha {φ : Reaction} (hf : regularOn φ h.R) :
      ContinuousOn (fun t => react p φ ε ((m.run 0 ε x).u t) ((m.run 0 ε x).v t)) (Icc 0 T) := by
    apply (actual_cont H hf).continuousOn.congr
    intro t ht
    rw [atTime,clip_eq ht]
  have hl := ip.rp.fc.fb.hL
  have hm := (mulXCLM p hl).continuous
  have hf := (((hm.comp_continuousOn (ha (h.W.region.fast.partial (1,0,0)))).clm_apply hu).add
    ((hm.comp_continuousOn (ha (h.W.region.fast.partial (0,1,0)))).clm_apply hv))
  have hg := ((QCLM.continuous.comp_continuousOn
    ((hm.comp_continuousOn (ha (h.W.region.slow.partial (1,0,0)))).clm_apply hu)).add
    (QCLM.continuous.comp_continuousOn
      ((hm.comp_continuousOn (ha (h.W.region.slow.partial (0,1,0)))).clm_apply hv)))
  exact ⟨hf,hg⟩

lemma trial_majorant (H : Motion h x y ε T) (D : Trial p ε T w) (k : ℕ) :
    Majorant T (trialCost ip.rp.fc.fb.hL k D (m.run 0 ε x)) := by
  obtain ⟨hf,hg⟩ := linear_cont H D.fast.2.1 D.contη
  exact (majorant_norm (hf.sub D.contF) p k).plus (majorant_norm (hg.sub D.contG) p k)

lemma bill_majorant (H : Motion h x y ε T) (hf : Continuous f) (hg : Continuous g)
    (k : ℕ) (σ : ℝ) : Majorant T (bill ip.rp.fc.fb.hL k m x y ε σ f g) := by
  obtain ⟨hu,hv⟩ := Regularize.actual_mild H
  obtain ⟨h₁,h₂⟩ := linear_cont H hu.2.1 hv.2.1
  have hc := ((H.free.2.2.sub h₁).const_smul σ⁻¹).sub hf.continuousOn
  have hd := (((slow_source_cont H).sub h₂).const_smul σ⁻¹).sub hg.continuousOn
  exact (majorant_norm hc p k).plus (majorant_norm hd p k)

end FoldExit.Coupling
