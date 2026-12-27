module

public import Solution.Background.LayerProfiles

@[expose] public section

/-! # Hessian components and the multiplier inside each fast response -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Principal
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
open FoldExit.Background
variable {ψ : Reaction} {Z : X →L[ℝ] X}

def hessian (d : ℕ) (φ : Reaction) : Reaction :=
  if d = 0 then dy (dy φ) else if d = 1 then dx (dy φ) else dx (dx φ)

def weight (p : Model) (fast : Bool) (d : ℕ) (φ : Reaction) (z : State) :=
  if fast then hessian 2 φ z else
    (if d = 1 then (2:ℝ) else 1) * hessian d φ z * dy p.f z ^ d

lemma hessian_regular (hf : regularOn φ δ) (d : ℕ) : regularOn (hessian d φ) δ := by
  unfold hessian
  split_ifs
  · exact (hf.partial (0,1,0)).partial (0,1,0)
  · exact (hf.partial (0,1,0)).partial (1,0,0)
  · exact (hf.partial (1,0,0)).partial (1,0,0)

lemma weight_regular (hR : Smoothing.Region ip δ) (hf : regularOn φ δ) (fast : Bool) (d : ℕ) :
    regularOn (weight p fast d φ) δ := by
  intro z hz
  cases fast
  · exact (contDiffAt_const.mul (hessian_regular hf d z hz)).mul
      ((hR.fast.partial (0,1,0) z hz).pow d)
  exact hessian_regular hf 2 z hz

lemma composition_bound (hR : Smoothing.Region ip δ) (hf : regularOn φ δ) :
    ∃ A > (0:ℝ), ∀ {u v : X} {ε : ℝ}, Range p δ ip.R_inc ε u v →
      ‖react p φ ε u v‖ ≤ A := by
  obtain ⟨M,hM,hm⟩ := tame_reaction ip.rp.fc.fb.hL hf 0 ip.hR_inc_pos.le hR.cover
  have hr := ip.hR_inc_pos
  refine ⟨M*(1+ip.R_inc),by positivity,?_⟩
  intro u v ε h
  exact sob_zero.mp (hm h.small h.fast h.slow (sob_zero.mpr h.fast) (sob_zero.mpr h.slow))

def along (p : Model) (φ : Reaction) (ε : ℝ) (r : Run) (T a s : ℝ) :=
  atTime p φ ε r T (s/a)

def limitField (p : Model) (φ : Reaction) (m : Family) (x : Input) (lam : Option ℝ) (s : ℝ) :=
  react p φ 0 (translated p m x lam s 0) (down p x.2)

lemma along_cont (H : Motion h x y ε T) (hf : regularOn φ h.R) (a : ℝ) :
    Continuous (along p φ ε (m.run 0 ε x) T a) :=
  (actual_cont H hf).comp (continuous_id.div_const a)

lemma along_bound (h : Setup ip B m E b θ I) (hf : regularOn φ h.R) :
    ∃ A > (0:ℝ), ∀ {x y ε T}, Motion h x y ε T → ∀ a s,
      ‖along p φ ε (m.run 0 ε x) T a s‖ ≤ A := by
  obtain ⟨A,hA,ha⟩ := composition_bound h.W.region hf
  exact ⟨A,hA,fun H a s => ha (H.pair (clip_mem H.time (s/a))).data.start⟩

lemma along_limit (J : Upper.Context h) (hx : x ∈ ball p B) (hs : regularData p x)
    (H : Scaling e l) (ha : FoldExit.allowed lam) (hr : approaches l lam)
    (hτ : 0 < τ) (hs' : 0 < s) (hf : regularOn φ h.R) :
    Tendsto (fun i => along p φ (e i) (m.run 0 (e i) x) (τ/e i) (l i) s) atTop
      (𝓝 (limitField p φ m x lam s)) := by
  obtain ⟨hu,hv⟩ := shifted J hx hs H ha hr hτ hs' (fun _ => le_refl (0:ℝ)) tendsto_const_nhds
  simp only [add_zero] at hu hv
  exact react_tendsto ip.rp.fc.fb.hL hf ((data h hx).range h.W.region ha hs'.le 0)
    (H.eps.mono_right nhdsWithin_le_nhds) hu hv

end FoldExit.Principal
