module

public import Solution.Positive.FixedClocks

public section

/-! # Comparison paths for a converging sequence of positive parameters -/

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

lemma zero_trial (p : Model) (he : 0 < ε) (ht : 0 ≤ T) (w : X) :
    Nonempty (Trial p ε T w) := by
  let f : ℝ → X := fun _ => 0
  have hf := Relaxation.frozen (p:=p) (z:=0) (w:=0) (fun j => by simp) ht
  refine ⟨f,fun t => heat p (ε*t) w,f,f,hf,?_,
    continuousOn_heat_apply_pair p (by fun_prop) (fun _ hs => mul_nonneg he.le hs.1)
      continuousOn_const,continuousOn_const,continuousOn_const⟩
  intro t hs
  have hz (r : ℝ) (hr : r ∈ uIcc 0 t) : heat p (ε*(t-r)) (f r) = 0 := by
    rw [uIcc_of_le hs.1] at hr
    rw [← heatCLM_eq_heat p _ (mul_nonneg he.le (sub_nonneg.mpr hr.2))]
    exact map_zero _
  rw [advance,intervalIntegral.integral_congr hz,intervalIntegral.integral_zero,smul_zero,add_zero]

theorem align_sequence (D : Variation hl a r₁ w) (ht : 0 < τ) (hr : τ/a ≤ r₁.t)
    (he : Tendsto e atTop (𝓝 a)) :
    ∃ tr : ∀ i, Trial p (e i) (τ/e i) w, ∀ᶠ i in atTop, Aligned D (tr i) := by
  have ha := D.solution.pos
  let B := fun (i : ℕ) (d : Trial p (e i) (τ/e i) w) => τ/e i ≤ r₁.t+1 → Aligned D d
  have hb (i : ℕ) (hi : 0 < e i) : ∃ d, B i d := by
    by_cases hh : τ/e i ≤ r₁.t+1
    · have hs : e i*(τ/e i)/a ≤ r₁.t+1 := by
        rw [mul_div_cancel₀ _ hi.ne']
        exact hr.trans (le_add_of_nonneg_right zero_le_one)
      obtain ⟨d,hd⟩ := align D hi hh hs
      exact ⟨d,fun _ => hd⟩
    exact ⟨(zero_trial p hi (div_pos ht hi).le w).some,fun h => (hh h).elim⟩
  obtain ⟨tr,htr⟩ := extend_trials p w ht e B hb
  have h₁ := (tendsto_const_nhds (x:=τ)).div he ha.ne'
  refine ⟨tr,?_⟩
  filter_upwards [he.eventually (lt_mem_nhds ha),
    h₁.eventually (gt_mem_nhds (hr.trans_lt (lt_add_one _)))] with i hi h₂
  exact htr _ hi h₂.le

lemma aligned_bound (D : Variation hl a r₁ w) :
    ∃ C, ∀ {ε T} {d : Trial p ε T w}, Aligned D d → Bounded d C := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn D.solution.cont
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn D.solution.source
  have hg : ContinuousOn D.slow (Icc 0 (r₁.t+1)) := D.solution.source.snd.const_smul a⁻¹
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨max A (max B C),?_⟩
  intro ε T d P s hs
  have h₁ : s ∈ Icc 0 (r₁.t+1) := ⟨hs.1,hs.2.trans P.fastTime⟩
  have ha := D.solution.pos
  have h₂ : ε*s/a ∈ Icc 0 (r₁.t+1) :=
    ⟨div_nonneg (mul_nonneg P.pos.le hs.1) ha.le,(div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs.2 P.pos.le) ha.le).trans P.slowTime⟩
  rw [P.fast,P.slow,P.f,P.g]
  exact ⟨((le_max_left _ _).trans (hA s h₁)).trans (le_max_left _ _),
    ((le_max_right _ _).trans (hA _ h₂)).trans (le_max_left _ _),
    ((le_max_left _ _).trans (hB s h₁)).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hC _ h₂).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end FoldExit.Positive
