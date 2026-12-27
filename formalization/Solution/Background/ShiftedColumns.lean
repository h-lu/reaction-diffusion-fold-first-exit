module

public import Solution.Background.ShiftedSample

@[expose] public section

/-! # Convergence of the two columns along translated time intervals -/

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
variable {φ₀ : ℕ → ℕ}

def potential (hl : 0 < p.L) (m : Family) (x : Input) (lam : Option ℝ) (s t : ℝ) :=
  (columns p 0 (translated p m x lam s t) (down p x.2)).first hl

def observer (hl : 0 < p.L) (m : Family) (x : Input) (lam : Option ℝ) (s t : ℝ) :=
  (columns p 0 (translated p m x lam s t) (down p x.2)).third hl

def atLead (hl : 0 < p.L) (m : Family) (x : Input) (τ : ℝ) (e : ℕ → ℝ) (i : ℕ) :=
  leadingOp hl (e i) (m.run 0 (e i) x) (τ/e i)

def atWatch (hl : 0 < p.L) (m : Family) (x : Input) (τ : ℝ) (e : ℕ → ℝ) (i : ℕ) :=
  watchingOp hl (e i) (m.run 0 (e i) x) (τ/e i)

lemma paths_cont (h : Setup ip B m E b θ I) (hx : x ∈ ball p B)
    (ha : FoldExit.allowed lam) (hs : 0 < s) :
    Continuous (potential ip.rp.fc.fb.hL m x lam s) ∧
    Continuous (observer ip.rp.fc.fb.hL m x lam s) := by
  have H := data h hx
  have hl := ip.rp.fc.fb.hL
  have hc := H.translated_cont ha hs.le
  have ht {φ : Reaction} (hf : regularOn φ h.R) :
      Continuous (fun t => react p φ 0 (translated p m x lam s t) (down p x.2)) :=
    continuous_iff_continuousAt.mpr fun t => react_tendsto hl hf (H.range h.W.region ha hs.le t)
      tendsto_const_nhds (hc.tendsto t) tendsto_const_nhds
  have hm := (mulXCLM p hl).continuous
  exact ⟨hm.comp (ht (h.W.region.fast.partial (1,0,0))),
    (continuous_const (y:=QCLM)).clm_comp (hm.comp (ht (h.W.region.slow.partial (1,0,0))))⟩

lemma columns_at_shift (J : Upper.Context h) (hx : x ∈ ball p B) (hs : regularData p x)
    (H : Scaling e l) (ha : FoldExit.allowed lam) (hr : approaches l lam)
    (hτ : 0 < τ) (hs' : 0 < s) (hn : ∀ i, 0 ≤ ts i) (ht : Tendsto ts atTop (𝓝 t)) :
    Tendsto (fun i => atLead ip.rp.fc.fb.hL m x τ e i (s/l i+ts i)) atTop
      (𝓝 (potential ip.rp.fc.fb.hL m x lam s t)) ∧
    Tendsto (fun i => atWatch ip.rp.fc.fb.hL m x τ e i (s/l i+ts i)) atTop
      (𝓝 (observer ip.rp.fc.fb.hL m x lam s t)) := by
  obtain ⟨hu,hv⟩ := shifted J hx hs H ha hr hτ hs' hn ht
  have hL := ip.rp.fc.fb.hL
  have ht' {φ : Reaction} (hf : regularOn φ h.R) := react_tendsto hL hf
    ((data h hx).range h.W.region ha hs'.le t) (H.eps.mono_right nhdsWithin_le_nhds) hu hv
  have hm := (mulXCLM p hL).continuous
  have h₁ := (hm.tendsto _).comp (ht' (h.W.region.fast.partial (1,0,0)))
  have h₂ := (hm.tendsto _).comp (ht' (h.W.region.slow.partial (1,0,0)))
  have hw : Continuous (fun A : X →L[ℝ] X => QCLM.comp A) := by fun_prop
  exact ⟨h₁,(hw.tendsto _).comp h₂⟩

end FoldExit.Background
