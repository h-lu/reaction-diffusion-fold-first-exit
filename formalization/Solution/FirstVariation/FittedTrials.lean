module

public import Solution.FirstVariation.TrialPointwise

public section

/-! # Vanishing integrated trial error for any smooth reaction in the setup -/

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

lemma fitted_exists (P : ∀ᶠ i in atTop, Motion h x (ys i) (e i) (τ/e i))
    (he : Tendsto e atTop (𝓝[>] (0:ℝ))) (ht : τ ∈ Ioc 0 θ)
    (hv : Member W (down p x.2)) (R₁ : Linearized W (down p x.2))
    (hL : 0 ≤ L) (hc : controlOn h x k L) (w : X) :
    ∃ tr : ∀ i, Trial p (e i) (τ/e i) w, Fitted R₁ w tr k := by
  have ht' : τ ∈ Ioo 0 (orbit m (down p x.2)).T := ⟨ht.1,
    (ht.2.trans h.time.2).trans_lt
      ((by linarith only [h.H.hb.1] : B.b/2 < 3*B.b/4).trans_le hv.window.lo)⟩
  let R := guide hv R₁ h.W.region ht' w
  obtain ⟨tr,hr⟩ := R.generate e
  have H : ∀ᶠ i in atTop, Lifted R (tr i) := P.mono fun i hi => hr i hi.param.1
  obtain ⟨C,hb⟩ := Lifted.bounded H
  refine ⟨tr,?_,?_,Lifted.eta H (τ/2)⟩
  · refine (tendsto_const_nhds (x:=(0:ℝ))).congr' ?_
    filter_upwards [H] with i hi
    rw [hi.tracks.path.1,norm_zero,mul_zero]
  refine Relaxation.mass_limit (C:=ceiling (dissipation p B.b) L C) ht.1 ?_
    (trial_point P he ht.2 hv H k)
  filter_upwards [P,hb] with i hi hi'
  exact ⟨hi.param.1,trial_majorant hi (tr i) k,
    fun t ht => trial_bound _ (hc hi t ht) hL hi' ht⟩

theorem trace_forcing (P : Base h x j α fast) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] 0))
    (hy : ys = waves p fast x j α ∘ N) (hs : h₁ = unitSeq p fast d α N e)
    (hw : B.δ < W.radius) (R₁ : Linearized W (down p x.2))
    (hq : total p a₁ b₁ f g = QCLM (total p a₁ b₁ f g))
    (hF : ∀ τ ∈ Ioc 0 θ, ∃ γ K : ℝ, ∃ F G : ℕ → ℝ → X,
      Measured ip m x τ γ K e l F G a₁ b₁ f g ∧
      accurate ip m x ys τ (depth p d) e h₁ l F G) :
    Trace h x ys e h₁ R₁ (total p a₁ b₁ f g) := by
  subst ys
  obtain ⟨L,hL,hc⟩ := actual_control P (depth p d)
  obtain ⟨n,hn'⟩ := Deep.cut_exists ip.rp.fc.fb.hL L
  obtain ⟨τ,ht,hs'⟩ := Deep.small_time (Deep.gain_positive p n (depth p d) h.W.slope)
    hL h.time.1
  obtain ⟨γ,K,F,G,hm,ha⟩ := hF τ ht
  have hP := (P.live hn he ht).mono fun _ hi => hi.toMotion
  obtain ⟨tr,hr⟩ := fitted_exists hP he ht (ball_member h.hh hw P.member) R₁ hL.le
    hc (total p a₁ b₁ f g)
  exact measured_trace P hn he rfl hs ht ⟨n,hn',hs'⟩ hL.le hc hm ha hq rfl hr

end FoldExit.FirstVariation
