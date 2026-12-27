module

public import Solution.Relaxation.PolynomialFields

public section

/-! # Differentiating the equilibrium and reduced reaction along the lower branch -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Relaxation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
open FoldExit.Regularize
variable {z₁ z₂ : ℝ → X}
variable {seqU : ℕ → ℝ → X}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m}

lemma root_twice (W : Sensitivity.Domain ip B m) (hv : RootField ip 0 v)
    (hh : 0 < (graph ip).height v) : ContDiffAt ℝ 2 (graph ip).lower v := by
  have hon := hv.lower
  have hinv := (W.chart.2.2.2.2.2.2 v hon.1 _ hon.2.1).1
  have hU : ContDiffAt ℝ 5 (fun x : ℝ × X => (graph ip).U x.1 x.2) ((graph ip).low v,v) :=
    hinv.2.2.2.2.1
  exact ContDiffAt.comp (f := fun y : X => ((graph ip).low y,y)) v (hU.of_le (by norm_num))
    (((hon.2.2.2.2.2.2 hh).2.1).prodMk contDiffAt_id)

lemma root_near (hv : RootField ip 0 v) (hh : 0 < (graph ip).height v) :
    ∀ᶠ y in 𝓝 v, onLower p 0 (graph ip) y := by
  have hc : ContinuousAt (graph ip).height v := by
    have h₁ : ContinuousAt (minimum ip) (Q v) :=
      (hgt_min_contDiffAt ip.rp.fc 0 hv.lower.1.2.2).continuousAt
    rw [height_formula]
    rw [← QCLM_eq_Q] at h₁
    exact avgCLM.continuous.continuousAt.sub (h₁.comp QCLM.continuous.continuousAt)
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hv.small),
    hc.eventually (lt_mem_nhds hh)] with y hy hy'
  exact (onLower_of_height_nonneg ip.rp 0 (proj_zero y) (hy.trans_le ip.hR_inc_le_V)
    (((norm_Q_le _).trans_lt hy).trans_le ip.hR_inc_le_Z) hy'.le).1

lemma lap_of_negative (h : invQCLM p w = lapToNeg1 p v) : lap p v w := by
  intro j
  have h₁ := congrArg (fun y : X => y j) h
  dsimp only at h₁
  rw [invQCLM_apply,lapToNeg1_apply,← neg_div,div_mul_eq_mul_div] at h₁
  exact (div_left_inj₀ (q_pos p j).ne').mp h₁

lemma tangent_equations (W : Sensitivity.Domain ip B m) (hv : RootField ip 0 v)
    (hh : 0 < (graph ip).height v) (hp : quadraticModel p) (w : X) :
    let u := (graph ip).lower v
    let z := fderiv ℝ (graph ip).lower v w
    lap p z (-(fastLinear p u z w)) ∧
    fderiv ℝ (reaction ip) v w = slowLinear p u v z w := by
  let g := graph ip
  let b : ℝ → X := fun t => v + t • w
  have h₀ : b 0 = v := by simp [b]
  have hb : HasDerivAt b w 0 := by
    simpa [b] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
  have hl := ip.rp.fc.fb.hL
  have hd := (root_twice W hv hh).differentiableAt (by norm_num)
  have hu : HasDerivAt (fun t => g.lower (b t)) (fderiv ℝ g.lower v w) 0 := by
    have hc : HasFDerivAt g.lower (fderiv ℝ g.lower v) (b 0) := h₀.symm ▸ hd.hasFDerivAt
    exact hc.comp_hasDerivAt _ hb
  have hf := fast_curve hl hp 0 hu hb
  have hg := slow_curve hl hp 0 hu hb
  rw [h₀] at hf hg
  constructor
  · have h₁ := (invQCLM p).hasFDerivAt.comp_hasDerivAt _ hf.neg
    have h₂ := (lapToNeg1 p).hasFDerivAt.comp_hasDerivAt _ hu
    have he : (lapToNeg1 p ∘ (fun t => g.lower (b t))) =ᶠ[𝓝 (0:ℝ)]
        invQCLM p ∘ (fun t => -(F p 0 0 (g.lower (b t)) (b t))) := by
      have ht := hb.continuousAt.tendsto
      rw [h₀] at ht
      filter_upwards [ht.eventually (root_near hv hh)] with t ht'
      exact (invQCLM_of_lap (lower_equilibrium W.chart ht').2).symm
    exact lap_of_negative ((h₁.congr_of_eventuallyEq he).unique h₂)
  · have hr := (slow_twice hl W.chart hv.lower hh).differentiableAt (by norm_num)
    have hc : HasFDerivAt (reaction ip) (fderiv ℝ (reaction ip) v) (b 0) := by
      rw [h₀]
      exact hr.hasFDerivAt
    exact (hc.comp_hasDerivAt _ hb).unique hg

end FoldExit.Relaxation
