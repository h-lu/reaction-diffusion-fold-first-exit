module

public import Solution.Positive.SampleErrors

@[expose] public section

/-! # Strong convergence of the two normalized fields at the restart times -/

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

def scaledGap (m : Family) (x y : Input) (ε σ s : ℝ) :=
  σ⁻¹ • (state (m.run 0 ε y) s - state (m.run 0 ε x) s)

lemma gap_eq (p : Model) (m : Family) (x y : Input) (H n : ℕ) (α ε s : ℝ) :
    scaledGap m x y ε (Separation.mass p H n α) s =
      (deltaU p m x y H n α ε s, deltaV p m x y H n α ε s) := by
  simp only [scaledGap,state,deltaU,deltaV,Injection.du,Injection.dv,errU,errV,proj_zero,
    Prod.mk_sub_mk,Prod.smul_mk]

lemma recover_difference {U V : ℕ → X} (hC : 0 < C)
    (hb : ∀ᶠ i in atTop, Sob p k (U i) C)
    (hd : Tendsto (fun i => lower p k (U i - V i)) atTop (𝓝 0))
    (hv : Tendsto V atTop (𝓝 v)) : Tendsto U atTop (𝓝 v) := by
  apply recover_strong hC hb
  have hh := hd.add (((lower p k).continuous.tendsto v).comp hv)
  simpa only [Function.comp_def,map_sub,sub_add_cancel,zero_add] using hh

lemma align_path {D : Variation hl a r₁ w} (ha : τ/a ≤ r₁.t)
    (hd : ∀ᶠ i in atTop, Aligned D (tr i))
    (he : Tendsto e atTop (𝓝 a)) (ht : 0 < τ)
    (hτ : Tendsto (fun i => e i*g i) atTop (𝓝 τ)) :
    Tendsto g atTop (𝓝 (τ/a)) ∧
    Tendsto (fun i => (tr i).ξ (g i)) atTop (𝓝 (D.path (τ/a)).1) ∧
    Tendsto (fun i => (tr i).η (g i)) atTop (𝓝 (D.path (τ/a)).2) := by
  have h₀ := D.solution.pos
  have h₁ : Tendsto g atTop (𝓝 (τ/a)) := by
    refine (hτ.div he h₀.ne').congr' ?_
    filter_upwards [hd] with i hi
    exact mul_div_cancel_left₀ _ hi.pos.ne'
  have hc : ContinuousAt D.path (τ/a) :=
    D.solution.cont.continuousAt (Icc_mem_nhds (div_pos ht h₀) (ha.trans_lt (lt_add_one _)))
  refine ⟨h₁,(hc.tendsto.comp h₁).fst_nhds.congr' ?_,
    (hc.tendsto.comp (hτ.div_const a)).snd_nhds.congr' ?_⟩
  · exact hd.mono fun _ hi => (hi.fast _).symm
  · exact hd.mono fun _ hi => (hi.slow _).symm

theorem restart (S : Slice J x H τ) (P : Batch h x H α τ ys N e w)
    (Q : Approach J x a A (fun _ => x) e) (D : Variation hl a (m.run 0 a x) w) :
    ∃ g : ℕ → ℝ, (∀ᶠ i in atTop, g i ∈ Icc 0 (τ/e i)) ∧ Tendsto g atTop (𝓝 (τ/a)) ∧
      Tendsto (fun i => scaledGap m x (ys i) (e i) (Separation.mass p H (N i) α) (g i))
        atTop (𝓝 (D.path (τ/a))) := by
  obtain ⟨tr,htr,hd,C,hC⟩ := fixed_consistency S P Q D
  obtain ⟨g,hg,hτ,hξ,hη⟩ := sample_errors S P htr
  have h₀ := S.short.1
  have ha := (div_le_div_of_nonneg_right S.localTime Q.limit.param.1.le).trans
    (later J Q.limit.param Q.base).le
  obtain ⟨h₁,h₂,h₃⟩ := align_path ha hd Q.parameters h₀ hτ
  have hb : ∀ᶠ i in atTop, ∀ t ∈ Icc 0 (τ/e i), ‖(tr i).η t‖ ≤ C :=
    hC.mono fun _ hi _ ht => (hi _ ht).2.1
  obtain ⟨M,hM,hb'⟩ := slice_smoothing S P htr hb (half_pos h₀) (H+5)
  have hh := ((hg.and (hτ.eventually (lt_mem_nhds (half_lt_self h₀)))).and hb').mono
    fun i hi => hi.2 (g i) hi.1.1 hi.1.2.le
  refine ⟨g,hg,h₁,?_⟩
  simp only [gap_eq]
  exact (recover_difference hM (hh.mono fun _ hi => hi.fast) hξ h₂).prodMk_nhds
    (recover_difference hM (hh.mono fun _ hi => hi.slow) hη h₃)

end FoldExit.Positive
