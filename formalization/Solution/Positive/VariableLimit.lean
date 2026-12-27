module

public import Solution.Positive.CommonEndpoint

public section

/-! # Uniform comparison until the varying endpoint -/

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

lemma Approach.full (P : Approach J x a A xs e) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
      ∀ s ∈ Icc 0 (orbitRun m xs e i).t,
      ‖state (orbitRun m xs e i) s - stoppedState (m.run 0 a x) s‖ ≤ q i := by
  obtain ⟨q,hq,hb⟩ := P.gap
  let r := m.run 0 a x
  have hθ := (tendsto_const_nhds (x:=θ)).div P.parameters P.limit.param.1.ne'
  have ht := later J P.limit.param P.base
  have hc := ((((P.time.sub_const r.t).abs.const_mul A).const_mul 2).add hq)
  rw [show (m.run 0 a x).t = r.t from rfl,sub_self,abs_zero,mul_zero,mul_zero,zero_add] at hc
  refine ⟨_,hc,?_⟩
  filter_upwards [P.data,hb,hθ.eventually (gt_mem_nhds ht)] with i hi hi' hθ' s hs
  let z := orbitRun m xs e i
  have ha := P.limit.bound
  rcases le_total s r.t with h₁|h₁
  · rw [stoppedState,min_eq_left h₁]
    exact (hi' _ ⟨hs.1,le_min hs.2 h₁⟩).trans (le_add_of_nonneg_left (by positivity))
  have h₂ := h₁.trans hs.2
  have h₃ := hi.1.drift hi.2 (show s ∈ Icc (θ/e i) z.t from ⟨hθ'.le.trans h₁,hs.2⟩)
  have h₄ := hi.1.drift hi.2 (show r.t ∈ Icc (θ/e i) z.t from ⟨hθ'.le,h₂⟩)
  have h₅ := hi' r.t ⟨P.limit.pos P.base |>.le,le_min h₂ le_rfl⟩
  rw [stoppedState,min_eq_right h₁,abs_of_nonneg (sub_nonneg.mpr h₂)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (state z r.t) _).trans (add_le_add ?_ h₅)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (state z z.t) _).trans
  rw [norm_sub_rev (state z s),two_mul]
  exact add_le_add (h₃.trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl h₁) ha.le)) h₄

lemma Approach.sample (P : Approach J x a A xs e) (ht : t ∈ Icc 0 (m.run 0 a x).t)
    (hg : Tendsto g atTop (𝓝 t)) (hi : ∀ᶠ i in atTop, g i ∈ Icc 0 (orbitRun m xs e i).t) :
    Tendsto (fun i => state (orbitRun m xs e i) (g i)) atTop (𝓝 (state (m.run 0 a x) t)) := by
  obtain ⟨q,hq,hb⟩ := P.full
  have hc := run_mild h P.base P.limit.param
  have hd := (stopped_cont hc.time hc.cont) t ht.1
  have h₁ := hd.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hg,hi.mono (fun _ hi => hi.1)⟩)
  have h₂ : Tendsto (fun i => state (orbitRun m xs e i) (g i) -
      stoppedState (m.run 0 a x) (g i)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hq
    exact (hi.and hb).mono fun _ h => h.2 _ h.1
  have hx := h₂.add h₁
  simp only [Function.comp_def,zero_add,sub_add_cancel] at hx
  rwa [stoppedState,min_eq_left ht.2] at hx

end FoldExit.Positive
