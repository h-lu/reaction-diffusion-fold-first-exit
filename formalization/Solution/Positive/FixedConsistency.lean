module

public import Solution.Positive.ClockSequence

public section

/-! # The positive parameter comparison has vanishing integrated defect -/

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

lemma aligned_matches (P : Approach J x a A (fun _ => x) e)
    (D : Variation hl a (m.run 0 a x) w) (hτ : τ ≤ θ)
    (hd : ∀ᶠ i in atTop, Aligned D (tr i)) (hs : s ∈ Ioc 0 τ) :
    Matches m x tr s := by
  let r := m.run 0 a x
  have ha := P.limit.param.1
  have hh : s/a ∈ Icc 0 r.t :=
    ⟨div_nonneg hs.1.le ha.le,(div_le_div_of_nonneg_right (hs.2.trans hτ) ha.le).trans
      (later J P.limit.param P.base).le⟩
  have h₁ := (tendsto_const_nhds (x:=s)).div P.parameters ha.ne'
  have h₂ : ∀ᶠ i in atTop, s/e i ∈ Icc 0 (m.run 0 (e i) x).t := by
    filter_upwards [P.data] with i hi
    have he := hi.1.param
    exact ⟨div_nonneg hs.1.le he.1.le,(div_le_div_of_nonneg_right (hs.2.trans hτ) he.1.le).trans
      (later J he P.base).le⟩
  have h₃ := P.sample hh h₁ h₂
  have hx : Tendsto (fun i => s/e i) atTop (𝓝[Icc 0 (r.t+1)] (s/a)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₁,hd.mono fun _ hi =>
      ⟨div_nonneg hs.1.le hi.pos.le,(div_le_div_of_nonneg_right hs.2 hi.pos.le).trans hi.fastTime⟩⟩
  have hy : s/a ∈ Icc 0 (r.t+1) := ⟨hh.1,hh.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  have hz := (D.solution.cont _ hy).tendsto.comp hx
  have hf : Tendsto (fun i => D.forcing (s/e i)) atTop (𝓝 (D.forcing (s/a))) :=
    (D.solution.source _ hy).tendsto.comp hx
  refine ⟨_,_,(D.path (s/a)).1,(D.path (s/a)).2,h₃.fst_nhds,h₃.snd_nhds,?_,?_,?_,?_⟩
  · exact hz.fst_nhds.congr' (hd.mono fun _ hi => (hi.fast _).symm)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hd] with i hi
    rw [hi.slow,mul_div_cancel₀ _ hi.pos.ne']
  · rw [← (D.values hh.2).1]
    exact hf.fst_nhds.congr' (hd.mono fun _ hi => (hi.f _).symm)
  · rw [← (D.values hh.2).2]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hd] with i hi
    rw [hi.g,mul_div_cancel₀ _ hi.pos.ne']

lemma fixed_consistency (S : Slice J x H τ) (P : Batch h x H α τ ys N e w)
    (Q : Approach J x a A (fun _ => x) e) (D : Variation hl a (m.run 0 a x) w) :
    ∃ tr : ∀ i, Trial p (e i) (τ/e i) w, Accurate m x tr ∧
      (∀ᶠ i in atTop, Aligned D (tr i)) ∧ ∃ C, ∀ᶠ i in atTop, Bounded (tr i) C := by
  have hr := (div_le_div_of_nonneg_right S.localTime Q.limit.param.1.le).trans
    (later J Q.limit.param Q.base).le
  obtain ⟨tr,hd⟩ := align_sequence D S.short.1 hr Q.parameters
  obtain ⟨C,hC⟩ := aligned_bound D
  have hb := hd.mono fun _ hi => hC hi
  refine ⟨tr,accurate_of_matches S.short.1 (P.live.mono fun _ hi => hi.toMotion) hb ?_
    (fun _ hs => aligned_matches Q D S.localTime hd hs),hd,C,hb⟩
  filter_upwards [hd] with i hi
  rw [hi.fast,D.solution.start]

end FoldExit.Positive
