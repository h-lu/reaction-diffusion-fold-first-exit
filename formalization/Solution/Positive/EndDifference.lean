module

public import Solution.Positive.VelocityLimit

@[expose] public section

/-! # Difference quotients on a shrinking final segment -/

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

def endVelocity (p : Model) (a : ℝ) (r : Run) := velocity p a (state r r.t)

def endSlope (p : Model) (ε : ℝ) (r : Run) (s : ℝ) :=
  if s = r.t then endVelocity p ε r else (r.t-s)⁻¹ • (state r r.t - state r s)

lemma end_identity (p : Model) (ε : ℝ) (r : Run) (s : ℝ) :
    state r r.t-state r s = (r.t-s) • endSlope p ε r s := by
  rw [endSlope]
  split
  · subst s
    simp
  next hs => rw [smul_inv_smul₀ (sub_ne_zero.mpr (Ne.symm hs))]

lemma end_estimate (P : Live J ε A) (hx : x ∈ ball p B)
    (hs : s ∈ Icc (θ/ε) (m.run 0 ε x).t) (hδ : 0 ≤ δ)
    (hb : ∀ t ∈ Icc s (m.run 0 ε x).t, ‖velocity p ε (state (m.run 0 ε x) t)-y‖ ≤ δ) :
    ‖endSlope p ε (m.run 0 ε x) s - y‖ ≤ δ := by
  let r := m.run 0 ε x
  rcases hs.2.eq_or_lt with h₁|h₁
  · rw [endSlope,ite_eq_left h₁]
    exact hb _ (right_mem_Icc.mpr hs.2)
  let f := fun t => state r t - t • y
  have h₀ := (div_pos h.time.1 P.param.1).le.trans hs.1
  have hc : ContinuousOn f (Icc s r.t) :=
    ((run_mild h hx P.param).cont.mono (Icc_subset_Icc_left h₀)).sub
      (continuousOn_id.smul continuousOn_const)
  have hh : ‖f r.t-f s‖ ≤ δ*(r.t-s) := by
    apply left_estimate h₁.le hδ hc
    intro t ht
    have hg : HasDerivWithinAt (fun t : ℝ => t • y) y (Iic t) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const y).hasDerivWithinAt (s:=Iic t)
    exact ⟨_,(P.motion hx ⟨hs.1.trans ht.1.le,ht.2.le⟩).1.sub hg,hb _ (Ioo_subset_Icc_self ht)⟩
  have he : f r.t-f s = (r.t-s) • (endSlope p ε r s-y) := by
    dsimp only [f]
    rw [sub_sub_sub_comm,end_identity p ε,← sub_smul,smul_sub]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr h₁),mul_comm δ] at hh
  exact le_of_mul_le_mul_left hh (sub_pos.mpr h₁)

lemma Approach.late (P : Approach J x a A xs e)
    (ht : Tendsto g atTop (𝓝 (m.run 0 a x).t)) :
    ∀ᶠ i in atTop, θ/e i < g i :=
  ((tendsto_const_nhds (x:=θ)).div P.parameters P.limit.param.1.ne').eventually_lt
    ht (later J P.limit.param P.base)

lemma Approach.closing (P : Approach J x a A xs e)
    (ht : Tendsto g atTop (𝓝 (m.run 0 a x).t))
    (hg : ∀ᶠ i in atTop, g i ≤ (orbitRun m xs e i).t) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc (g i) (orbitRun m xs e i).t,
      ‖Positive.velocity p (e i) (state (orbitRun m xs e i) s) - endVelocity p a (m.run 0 a x)‖ ≤ δ := by
  let bad (i : ℕ) (s : ℝ) := s ∈ Icc (g i) (orbitRun m xs e i).t ∧
    δ < ‖Positive.velocity p (e i) (state (orbitRun m xs e i) s) - endVelocity p a (m.run 0 a x)‖
  classical
  let f (i : ℕ) := if h : ∃ s, bad i s then h.choose else g i
  have hf : ∀ᶠ i in atTop, f i ∈ Icc (g i) (orbitRun m xs e i).t := by
    filter_upwards [hg] with i hi
    unfold f
    split
    next h => exact h.choose_spec.1
    exact left_mem_Icc.mpr hi
  have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le' ht P.time
    (hf.mono fun _ hi => hi.1) (hf.mono fun _ hi => hi.2)
  have hl := P.velocity hh ((hf.and (P.late ht)).mono fun _ hi => ⟨hi.2.le.trans hi.1.1,hi.1.2⟩)
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hl).eventually (gt_mem_nhds hd)]
    with i hi s hs
  by_contra! hb
  have hex : ∃ s, bad i s := ⟨s,hs,hb⟩
  have hx : bad i (f i) := by rw [show f i = hex.choose from dite_eq_left hex]; exact hex.choose_spec
  exact (not_lt.mpr hi.le) hx.2

lemma Approach.slope (P : Approach J x a A xs e)
    (ht : Tendsto g atTop (𝓝 (m.run 0 a x).t))
    (hg : ∀ᶠ i in atTop, g i ≤ (orbitRun m xs e i).t) :
    Tendsto (fun i => endSlope p (e i) (orbitRun m xs e i) (g i)) atTop
      (𝓝 (endVelocity p a (m.run 0 a x))) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  filter_upwards [P.data,hg,P.late ht,P.closing ht hg (half_pos hd)] with i hi h₁ h₂ h₃
  rw [dist_eq_norm]
  exact (end_estimate hi.1 hi.2 ⟨h₂.le,h₁⟩ (half_pos hd).le h₃).trans_lt (half_lt_self hd)

end FoldExit.Positive
