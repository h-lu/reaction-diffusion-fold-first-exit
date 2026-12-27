module

public import Solution.Phase.ReferenceTracking

@[expose] public section

/-! # Convergence of the graph arguments up to reduced contact -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Phase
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
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}
variable {N : ι → ℕ} {uT : ι → ℝ}

abbrev argsAt (r : Run) (t : ℝ) := (avg (r.u t),r.v t)
abbrev refArgs (m : Family) (x : Input) (e : ℕ → ℝ) (i : ℕ) (t : ℝ) :=
  argsAt (reference m x e i) t
abbrev reducedArgs (ip : IncomingParams p) (z : Contact) (S : ℝ) :=
  ((chart ip).low (z.path S),z.path S)

lemma lower_limit {u : ι → X} (hv : onLower p 0 (chart ip) v)
    (hu : ∀ᶠ i in l, onLower p 0 (chart ip) (u i)) (ht : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => (chart ip).low (u i)) l (𝓝 ((chart ip).low v)) := by
  have hi := (tendsto_iff_norm_sub_tendsto_zero.mp ht).sqrt.const_mul
    (Real.sqrt ((12/5:ℝ)*(1+2*ip.rp.fc.fb.C_z)))
  rw [Real.sqrt_zero,mul_zero] at hi
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hu.mono fun _ h => by rw [Real.norm_eq_abs]; exact low_holder_half _ _ h hv) hi)

lemma pre_args (P : Travel d x τ ρ A M K e g ξ qs)
    (hN : Tendsto N l atTop) (hS : S ∈ Icc 0 (contact p 0 m x).T)
    (ht : Tendsto (fun i => e (N i)*uT i) l (𝓝 S))
    (hb : ∀ᶠ i in l, uT i ∈ Icc (τ/e (N i)) (cutAt (contact p 0 m x) (e (N i)) M)) :
    Tendsto (fun i => refArgs m x e (N i) (uT i)) l
      (𝓝 (reducedArgs ip (contact p 0 m x) S)) := by
  let z := contact p 0 m x
  let v := fun i => (reference m x e (N i)).v (uT i)
  let u := fun i => (reference m x e (N i)).u (uT i)
  have hp := (hN.eventually P.path).and hb
  have hd : ∀ᶠ i in l, let t := e (N i)*uT i
      t ∈ Icc 0 z.T ∧ onLower p 0 (chart ip) (v i) ∧
        ‖v i-z.path t‖ ≤ trackCost h a*η (e (N i)) ∧
        |avg (u i)-(chart ip).low (v i)| ≤ trackCost h a*η (e (N i)) := by
    filter_upwards [hp] with i hh
    have hi := hh.1
    have hj := hi.slab.first _ ⟨hh.2.1,hh.2.2.trans hi.cut.2⟩
    have Q := h.H.entry 0 x P.base _ hj.param
    have hr := (cut_identity z hi.slab.eps M).ge.trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hh.2.2 hi.slab.eps.le) _)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := entry_estimate Q P.level.1 hi.outer.large hj.late hr
    exact ⟨h₁,h₂,h₃,(lag_by_distance ip 0 _ _ (Q.small_fields _ hj.clock).2).trans h₄⟩
  have h₀ : Tendsto (fun i => trackCost h a*η (e (N i))) l (𝓝 0) := by
    simpa using ((eta_at_zero.comp P.fine.eps).comp hN).const_mul (trackCost h a)
  have hz := (input_red h.H 0 P.base).red
  have hc : Tendsto (fun i => z.path (e (N i)*uT i)) l (𝓝 (z.path S)) :=
    (hz.2.1.2.1 S hS).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht,hd.mono fun _ hi => hi.1⟩)
  have hv : Tendsto v l (𝓝 (z.path S)) := by
    have h₁ := tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (hd.mono fun _ hi => hi.2.2.1) h₀)
    simpa only [sub_add_cancel,zero_add] using h₁.add hc
  have hl := lower_limit (hz.2.2.1 S hS) (hd.mono fun _ hi => hi.2.1) hv
  have h₁ : Tendsto (fun i => avg (u i)-(chart ip).low (v i)) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (hd.mono fun _ hi => by rw [Real.norm_eq_abs]; exact hi.2.2.2) h₀)
  have h₂ := h₁.add hl
  simp only [sub_add_cancel,zero_add] at h₂
  exact h₂.prodMk_nhds hv

end FoldExit.Phase
