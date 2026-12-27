module

public import Solution.Positive.LateVelocity

public section

/-! # Convergence of the actual velocities up to a varying terminal time -/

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

lemma lap_limit {xs : ℕ → X} (hc : 0 < C)
    (hs : ∀ᶠ i in atTop, Sob p 4 (xs i) C ∧ lap p (xs i) (lapOf p (xs i)))
    (hx : Tendsto xs atTop (𝓝 u)) (hu : lap p u (lapOf p u)) :
    Tendsto (fun i => lapOf p (xs i)) atTop (𝓝 (lapOf p u)) := by
  refine recover_strong (k:=2) (p:=p) hc (hs.mono fun _ hi => lap_estimate hi.1 hi.2) ?_
  simp only [lower_two,invQCLM_of_lap hu]
  apply (((lapToNeg1 p).continuous.tendsto _).comp hx).congr'
  exact hs.mono fun _ hi => (invQCLM_of_lap hi.2).symm

lemma velocity_limit (hp : quadraticModel p) (hl : 0 < p.L)
    (he : Tendsto e atTop (𝓝 a)) (hx : Tendsto xs atTop (𝓝 x))
    (hu : Tendsto (fun i => lapOf p (xs i).1) atTop (𝓝 (lapOf p x.1)))
    (hv : Tendsto (fun i => lapOf p (xs i).2) atTop (𝓝 (lapOf p x.2))) :
    Tendsto (fun i => velocity p (e i) (xs i)) atTop (𝓝 (velocity p a x)) := by
  have h₁ := hx.fst_nhds
  have h₂ := hx.snd_nhds
  have h₃ := (QCLM.continuous.tendsto _).comp (product_tendsto hl h₁ (product_tendsto hl h₂ h₂))
  have h₄ := hu.add ((product_tendsto hl h₁ h₁).sub h₂)
  have h₅ := he.smul (hv.add (h₃.const_add (flat (-1))))
  simpa only [velocity,fast_field hl hp,slow_field hl hp,Function.comp_def,QCLM_eq_Q] using
    h₄.prodMk_nhds h₅

lemma Approach.velocity (P : Approach J x a A xs e)
    (ht : Tendsto g atTop (𝓝 (m.run 0 a x).t))
    (hg : ∀ᶠ i in atTop, g i ∈ Icc (θ/e i) (orbitRun m xs e i).t) :
    let r := m.run 0 a x
    Tendsto (fun i => Positive.velocity p (e i) (state (orbitRun m xs e i) (g i))) atTop
      (𝓝 (Positive.velocity p a (state r r.t))) := by
  have hh := P.sample (right_mem_Icc.mpr (P.limit.pos P.base).le) ht
    ((P.data.and hg).mono fun _ hi => ⟨(div_pos h.time.1 hi.1.1.param.1).le.trans hi.2.1,hi.2.2⟩)
  obtain ⟨C,hC,hb⟩ := positive_fields h.smooth ⟨h.width.pos,h.width.one⟩ 4
  have hv := (P.limit.motion P.base (right_mem_Icc.mpr (later J P.limit.param P.base).le)).2
  apply velocity_limit P.model ip.rp.fc.fb.hL P.parameters hh
  · refine lap_limit hC ?_ hh.fst_nhds hv.1
    filter_upwards [P.data,hg] with i hi hi'
    have he := hi.1.param
    exact ⟨(hb 0 _ hi.2 _ he _ ⟨(div_pos h.time.1 he.1).le.trans hi'.1,hi'.2⟩
      ((div_le_iff₀' he.1).mp hi'.1)).fast,(hi.1.motion hi.2 hi').2.1⟩
  · refine lap_limit hC ?_ hh.snd_nhds hv.2
    filter_upwards [P.data,hg] with i hi hi'
    have he := hi.1.param
    exact ⟨(hb 0 _ hi.2 _ he _ ⟨(div_pos h.time.1 he.1).le.trans hi'.1,hi'.2⟩
      ((div_le_iff₀' he.1).mp hi'.1)).slow,(hi.1.motion hi.2 hi').2.2⟩

end FoldExit.Positive
