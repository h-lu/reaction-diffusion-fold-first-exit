module

public import Solution.Phase.ScaledErrors

public section

/-! # Vanishing of the normalized remainder at regular and terminal times -/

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
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m} {y₀ : ℝ × X}

lemma decay_limit (P : Fine e g) (hp : 0 < p.L) (hs : τ < S)
    (hN : Tendsto N l atTop) (ht : Tendsto (fun i => e (N i)*uT i) l (𝓝 S)) :
    Tendsto (fun i => transient p τ (e (N i)) (uT i)) l (𝓝 0) := by
  obtain ⟨t,h₁,h₂⟩ := exists_between hs
  have hc := mul_pos (half_pos (mu_pos hp (show 0 < (1:ℕ) from one_pos))) (sub_pos.mpr h₁)
  refine squeeze_zero' (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_
    ((Relaxation.exp_limit hc P.eps).comp hN)
  filter_upwards [hN.eventually P.positive,ht.eventually (lt_mem_nhds h₂)] with i he hi
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_le_neg_iff,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (mu_nonneg _ _) (by norm_num))
  rw [sub_div]
  exact sub_le_sub ((div_le_iff₀' he).mpr hi.le) le_rfl

lemma error_limit (P : Travel d x τ ρ A M K e g ξ qs) (hs : τ < S)
    (hN : Tendsto N l atTop) (ht : Tendsto (fun i => e (N i)*uT i) l (𝓝 S))
    (hb : ∀ᶠ i in l, uT i ∈ Icc (τ/e (N i)) (last ip m x e ρ (N i))) :
    Tendsto (fun i => linearError ip (reference m x e (N i)) (qs (N i)) (ξ (N i))
      (g (N i)) (uT i)) l (𝓝 0) ∧
    Tendsto (fun i => (g (N i))⁻¹ • residualX ip (reference m x e (N i)) (qs (N i))
      (ξ (N i)) (uT i)) l (𝓝 0) := by
  have h₁ := (decay_limit P.fine ip.rp.fc.fb.hL hs hN ht).mul_const ((1+B₀.K)*A)
  have h₂ := (((eta_at_zero.comp P.fine.eps).comp hN).pow 2).const_mul (amplitudeX d K A)
  have h₃ := (P.fine.ratio.comp hN).const_mul (B₀.C*(amplitudeX d K A)^2)
  have hz : Tendsto (fun i => scalarCost d A K τ (e (N i)) (g (N i)) (uT i)) l (𝓝 0) := by
    simpa [scalarCost] using h₃.add ((h₁.const_mul (μ p 1/8)).add
      (h₂.const_mul B₀.remainder))
  have hw : Tendsto (fun i => normalCost d A K τ (e (N i)) (uT i)) l (𝓝 0) := by
    simpa [normalCost] using h₁.add (h₂.const_mul B₀.gain)
  have he := (hN.eventually (P.path.and P.fine.pos)).and hb
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz),
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ hw)⟩
  · filter_upwards [he] with _ hi
    rw [Real.norm_eq_abs]
    exact (scaled_mean hi.1.1 hi.1.2 hi.2).2
  exact he.mono fun _ hi => scaled_normal hi.1.1 hi.1.2 hi.2

lemma band_range (hs : τ < S) (e χ : ℕ → ℝ) :
    ∀ᶠ u in band hs e χ, u.2 ∈ Icc (τ/e u.1) (χ u.1) := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hs
  filter_upwards [band_interval hs ht e χ] with _ hi
  exact ⟨(div_le_div_of_nonneg_right ht.1.le hi.1.le).trans hi.2.1,hi.2.2⟩

theorem terminal_forcing (P : Travel d x τ ρ A M K e g ξ qs) (J : Upper.Context h)
    (hv : Av p 0 (chart ip) (contact p 0 m x) v = 0)
    (hV : FinalControl (contact p 0 m x).T τ e (last ip m x e ρ) (normV m x e g ξ qs) v) :
    Tendsto (fun u : Moment => slopeError ip (reference m x e u.1) (qs u.1) (ξ u.1)
      (g u.1) u.2) (band P.time.2 e (last ip m x e ρ)) (𝓝 0) := by
  have he := (error_limit (uT:=Prod.snd) P P.time.2 (band_index _ _ _)
    (band_time P.time.2 (last_time P)) (band_range _ _ _)).1
  simpa only [linearError,normV,sub_add_cancel,zero_add] using he.add (terminal_cancel P J hv hV)

end FoldExit.Phase
