module

public import Solution.Positive.LinearTransfer

public section

/-! # Transfer of the normalized perturbation to the earlier exit -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Positive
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
variable {lam : Option ℝ} {hl : 0 < p.L}
open FoldExit.Relaxation
variable {d₁ d₂ T₀ T₁ d₀ : ℝ} {a₀ b₀ : Input} {r₀ : Run}
  {Y₁ Y₂ F₀ G₀ : ℝ → Input} {A₀ A₁ : ℝ → Input →L[ℝ] Input}
variable {E' : ℝ} {rs rs' : ℕ → Run} {xs : ℕ → Input}

lemma cost_small (M T : ℝ) (hσ : 0 < σ) :
    ∃ δ ∈ Ioc (0:ℝ) 1, cost (M+1) T M (δ*M) δ < σ := by
  have hc : Continuous (fun d => cost (M+1) T M (d*M) d) := by unfold cost; fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have h₁ : cost (M+1) T M (0*M) 0 < σ := by simpa only [cost,zero_mul,add_zero,mul_zero] using hσ
  exact ((eventually_mem_set.mpr (Ioc_mem_nhdsGT one_pos)).and (ht.eventually (gt_mem_nhds h₁))).exists

lemma before_endpoint {scale : ℕ → ℝ} (P : Approach J x a A ys e)
    (g : ℕ → ℝ) (hg : ∀ᶠ i in atTop, g i ∈ Icc 0 (commonEnd m x (ys i) (e i)))
    {D : Variation hl a (m.run 0 a x) w}
    (h₀ : Tendsto (fun i => ‖scaledGap m x (ys i) (e i) (scale i) (g i)-D.path (g i)‖) atTop (𝓝 0)) :
    Tendsto (fun i => scaledGap m x (ys i) (e i) (scale i) (commonEnd m x (ys i) (e i)))
      atTop (𝓝 (D.path (m.run 0 a x).t)) := by
  let r := m.run 0 a x
  let u := fun i => commonEnd m x (ys i) (e i)
  have hr := P.limit.pos P.base
  obtain ⟨M,hM⟩ := control_exists D hr.le (run_mild h P.base P.limit.param).cont
  have ht := P.common.eventually (gt_mem_nhds (lt_add_one r.t))
  have hd : ContinuousAt D.path r.t :=
    D.solution.cont.continuousAt (Icc_mem_nhds hr (lt_add_one r.t))
  have hu := hd.tendsto.comp P.common
  have hx : Tendsto (fun i => scaledGap m x (ys i) (e i) (scale i) (u i) - D.path (u i))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun σ hσ => ?_
    obtain ⟨δ,hδ,hc⟩ := cost_small M (r.t+1) hσ
    filter_upwards [hg,P.data,ht,P.operator hl hδ.1,h₀.eventually (gt_mem_nhds hδ.1),
      (relative_limit P.parameters).eventually (gt_mem_nhds hδ.1)] with i hi he hi' hb hq he'
    have h₁ := secant_solution hl h P.model he.1.param P.base he.2 hi (scale i)
    rw [dist_zero_right]
    exact (propagate hM h₁ hi.1 hi'.le hδ.2 (fun t ht' => hb t ⟨hi.1.trans ht'.1,ht'.2⟩)
      hq.le he'.le).trans_lt hc
  simpa only [Function.comp_def,sub_add_cancel,zero_add,u] using hx.add hu

theorem positive_endpoint (S : Slice J x H τ) (P : Batch h x H α τ ys N e w)
    (Q : Approach J x a A ys e) (D : Variation hl a (m.run 0 a x) w) :
    Tendsto (fun i => scaledGap m x (ys i) (e i) (Separation.mass p H (N i) α)
      (commonEnd m x (ys i) (e i))) atTop (𝓝 (D.path (m.run 0 a x).t)) := by
  obtain ⟨g,hg,hg',h₁⟩ := restart S P Q.fixed D
  have ha := Q.limit.param.1
  have hr := (div_le_div_of_nonneg_right S.localTime ha.le).trans_lt (later J Q.limit.param Q.base)
  have ht : ContinuousAt D.path (τ/a) := D.solution.cont.continuousAt
    (Icc_mem_nhds (div_pos S.short.1 ha) (hr.trans (lt_add_one _)))
  have hd := (h₁.sub (ht.tendsto.comp hg')).norm
  rw [sub_self,norm_zero] at hd
  apply before_endpoint Q g _ hd
  filter_upwards [hg,P.live] with i hi hi'
  exact ⟨hi.1,hi.2.trans (le_min hi'.live.1 hi'.live.2)⟩

end FoldExit.Positive
