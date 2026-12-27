module

public import Solution.Positive.FixedConsistency

@[expose] public section

/-! # Recovering both components close to the far end of a short comparison interval -/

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

def preferred (ε τ : ℝ) (Z : ℝ → ℝ) (s : ℝ) :=
  s ∈ Icc 0 (τ/ε) ∧ IsMinOn (fun t => Z t+(τ-ε*t)) (Icc 0 (τ/ε)) s

lemma sample_exists (he : 0 < ε) (ht : 0 < τ) (hZ : Majorant (τ/ε) Z) :
    ∃ s, preferred ε τ Z s :=
  isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (div_pos ht he).le)
    (hZ.cont.add (by fun_prop : ContinuousOn (fun t => τ-ε*t) (Icc 0 (τ/ε))))

lemma sample_estimate (he : 0 < ε) (hZ : Majorant (τ/ε) Z) (hs : preferred ε τ Z s)
    (hδ : δ ∈ Ioc 0 τ) (hm : mass ε (τ/ε) Z < δ*δ) :
    Z s + (τ-ε*s) < 2*δ := by
  have hd := hδ.1
  have h₀ := div_nonneg (sub_nonneg.mpr hδ.2) he.le
  have h₁ := div_lt_div_of_pos_right (sub_lt_self τ hd) he
  obtain ⟨t,ht,ht'⟩ := choose_time he hZ h₀ h₁ le_rfl
  rw [mul_sub,mul_div_cancel₀ _ he.ne',mul_div_cancel₀ _ he.ne',sub_sub_cancel] at ht'
  have h₂ := lt_of_mul_lt_mul_left (ht'.trans_lt hm) hd.le
  have h₃ := (div_le_iff₀' he).mp ht.1
  refine (hs.2 (show t ∈ Icc 0 (τ/ε) from ⟨h₀.trans ht.1,ht.2⟩)).trans_lt ?_
  dsimp only
  linarith only [h₂,h₃]

theorem terminal_sample {f : ℕ → ℝ → ℝ} (ht : 0 < τ)
    (hp : ∀ᶠ i in atTop, 0 < e i ∧ Majorant (τ/e i) (f i))
    (hm : Tendsto (fun i => mass (e i) (τ/e i) (f i)) atTop (𝓝 0)) :
    ∃ g : ℕ → ℝ, (∀ᶠ i in atTop, g i ∈ Icc 0 (τ/e i)) ∧
      Tendsto (fun i => e i*g i) atTop (𝓝 τ) ∧ Tendsto (fun i => f i (g i)) atTop (𝓝 0) := by
  have hex (i : ℕ) : ∃ s, 0 < e i ∧ Majorant (τ/e i) (f i) → preferred (e i) τ (f i) s := by
    by_cases hh : 0 < e i ∧ Majorant (τ/e i) (f i)
    · obtain ⟨s,hs⟩ := sample_exists hh.1 ht hh.2
      exact ⟨s,fun _ => hs⟩
    exact ⟨0,fun h => (hh h).elim⟩
  choose g hg using hex
  have h₀ := hp.mono fun i hi => (hg i hi).1
  have h₁ : ∀ᶠ i in atTop, 0 ≤ f i (g i) ∧ 0 ≤ τ-e i*g i :=
    hp.mono fun i hi => ⟨hi.2.nn _ (hg i hi).1,sub_nonneg.mpr (scaled_mem hi.1 (hg i hi).1).2⟩
  have h₂ : Tendsto (fun i => f i (g i) + (τ-e i*g i)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    have hδ : min (δ/2) τ ∈ Ioc 0 τ := ⟨lt_min (half_pos hd) ht,min_le_right _ _⟩
    filter_upwards [hp,h₁,hm.eventually (gt_mem_nhds (mul_pos hδ.1 hδ.1))] with i hi hn hmi
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (add_nonneg hn.1 hn.2)]
    apply (sample_estimate hi.1 hi.2 (hg i hi) hδ hmi).trans_le
    linarith only [min_le_left (δ/2) τ]
  have hx : Tendsto (fun i => τ-e i*g i) atTop (𝓝 0) :=
    squeeze_zero' (h₁.mono fun _ hi => hi.2) (h₁.mono fun _ hi => le_add_of_nonneg_left hi.1) h₂
  refine ⟨g,h₀,?_,squeeze_zero' (h₁.mono fun _ hi => hi.1)
    (h₁.mono fun _ hi => le_add_of_nonneg_right hi.2) h₂⟩
  simpa only [sub_sub_cancel,sub_zero] using hx.const_sub τ

end FoldExit.Positive
