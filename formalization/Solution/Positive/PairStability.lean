module

public import Solution.Positive.TangentFlow

@[expose] public section

/-! # A stability estimate with different slow diffusivities -/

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

def relative (ε a : ℝ) := |ε-a|/a

lemma relative_nn (ε : ℝ) (ha : 0 < a) : 0 ≤ relative ε a := div_nonneg (abs_nonneg _) ha.le

lemma relative_limit (he : Tendsto e atTop (𝓝 a)) :
    Tendsto (fun i => relative (e i) a) atTop (𝓝 0) := by
  simpa only [relative,sub_self,abs_zero,zero_div] using
    ((he.sub_const a).abs.div_const a)

lemma heat_speed (p : Model) (ha : 0 < a) (he : 0 ≤ ε) (ht : 0 ≤ t) (x : Input) :
    ‖pairHeat p ε t x - pairHeat p a t x‖ ≤ relative ε a * ‖x‖ := by
  have hh := relative_nn ε ha
  rcases ht.eq_or_lt with h₀|ht
  · simp only [← h₀,pairHeat,mul_zero,sub_self,norm_zero]
    exact mul_nonneg hh (norm_nonneg _)
  change max ‖heat p (1*t) x.1 - heat p (1*t) x.1‖
    ‖heat p (ε*t) x.2 - heat p (a*t) x.2‖ ≤ _
  rw [sub_self,norm_zero]
  apply max_le (mul_nonneg hh (norm_nonneg _))
  apply (heat_change_abs p (mul_nonneg he ht.le) (mul_pos ha ht) x.2).trans
  rw [← sub_mul,abs_mul,abs_of_pos ht,mul_div_mul_right _ _ ht.ne']
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hh

lemma heat_gap (p : Model) (ha : 0 < a) (he : 0 ≤ ε) (ht : 0 ≤ t) (x y : Input) :
    ‖pairHeat p ε t x - pairHeat p a t y‖ ≤ ‖x-y‖ + relative ε a * ‖y‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (pairHeat p ε t y) _).trans
    (add_le_add (pair_contraction p he ht x y) (heat_speed p ha he ht y))

lemma PairMild.gap (P : PairMild p ε s T x F₀ Y₁) (Q : PairMild p a s T y G₀ Y₂)
    (ht : t ∈ Icc s T) (hb : ∀ r ∈ Icc s T,
      ‖F₀ r-G₀ r‖ + relative ε a * ‖G₀ r‖ ≤ C+L*‖Y₁ r-Y₂ r‖) :
    ‖Y₁ t-Y₂ t‖ ≤ (‖x-y‖ + relative ε a * ‖y‖) + (t-s)*C +
      L*∫ r in s..t, ‖Y₁ r-Y₂ r‖ := by
  have hd : IntervalIntegrable (fun r => ‖Y₁ r-Y₂ r‖) volume s t :=
    (((P.cont.sub Q.cont).norm).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  rw [P.eqn t ht,Q.eqn t ht,add_sub_add_comm,← intervalIntegral.integral_sub
    (pair_integrable p P.pos.le P.source ht) (pair_integrable p Q.pos.le Q.source ht),add_assoc]
  apply (norm_add_le _ _).trans
  refine add_le_add (heat_gap p Q.pos P.pos.le (sub_nonneg.mpr ht.1) x y) ?_
  have hx : (t-s)*C + L*(∫ r in s..t, ‖Y₁ r-Y₂ r‖) =
      ∫ r in s..t, C+L*‖Y₁ r-Y₂ r‖ := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hd.const_mul L),
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul]
  rw [hx]
  apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _ (intervalIntegrable_const.add (hd.const_mul L))
  filter_upwards with r hr
  exact (heat_gap p Q.pos P.pos.le (sub_nonneg.mpr hr.2) _ _).trans (hb r ⟨hr.1.le,hr.2.trans ht.2⟩)

end FoldExit.Positive
