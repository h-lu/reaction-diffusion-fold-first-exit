module

public import Solution.Deep.HeatDelay

public section

/-! # Time integrals of heat-transported sources and their first moments -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Deep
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

lemma smul_le_mass (he : 0 ≤ ε) (ht : t ∈ Icc 0 T) (hz : Majorant T Z)
    (hb : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ Z s) :
    ‖ε • ∫ s in (0:ℝ)..t, f s‖ ≤ mass ε T Z := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le ht.1
    (ae_of_all _ (fun s hs => hb s (Ioc_subset_Icc_self hs))) ((hz.smaller ht.2).integrable ht.1)
  have h₂ := kernel_zero ht hz he
  simp only [kernel,neg_zero,zero_mul,Real.exp_zero,one_mul,intervalIntegral.integral_const_mul] at h₂
  exact (mul_le_mul_of_nonneg_left h₁ he).trans h₂

lemma advance_le (he : 0 ≤ ε) (ht : t ∈ Icc 0 T) (hf : ContinuousOn f (Icc 0 T))
    (hz : Majorant T Z) (hb : ∀ s ∈ Icc 0 t, ‖lower p k (f s)‖ ≤ Z s) :
    ‖lower p k (advance p ε f t)‖ ≤ mass ε T Z := by
  rw [advance_lower _ _ he hf ht]
  apply smul_le_mass he ht hz
  intro s hs
  have hp := mul_nonneg he (sub_nonneg.mpr hs.2)
  rw [lower_heat _ _ hp]
  exact (norm_heat_le _ hp _).trans (hb s hs)

lemma advance_delay (he : 0 ≤ ε) (ht : t ∈ Icc 0 T) (hf : ContinuousOn f (Icc 0 T))
    (hz : Majorant T Z) (hb : ∀ s ∈ Icc 0 t, ε*s*‖lower p k (f s)‖ ≤ Z s) :
    ‖lower p (2+k) (advance p ε f t) -
      heat p (ε*t) (ε • ∫ s in (0:ℝ)..t, lower p (2+k) (f s))‖ ≤ mass ε T Z := by
  let A := heatCLM p (ε*t) (mul_nonneg he ht.1)
  have h₁ := heat_integrable he hf ht p
  have h₂ : IntervalIntegrable (fun s => lower p (2+k) (f s)) volume 0 t :=
    ((lower p (2+k)).continuous.comp_continuousOn
    (hf.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have h₃ : IntervalIntegrable (fun s => lower p (2+k) (heat p (ε*(t-s)) (f s))) volume 0 t :=
    ⟨(lower p (2+k)).integrable_comp h₁.1,(lower p (2+k)).integrable_comp h₁.2⟩
  have h₄ : IntervalIntegrable (fun s => A (lower p (2+k) (f s))) volume 0 t :=
    ⟨A.integrable_comp h₂.1,A.integrable_comp h₂.2⟩
  rw [advance_lower _ _ he hf ht,← heatCLM_eq_heat p _ (mul_nonneg he ht.1),map_smul,
    ← A.intervalIntegral_comp_comm h₂,← smul_sub,← intervalIntegral.integral_sub h₃ h₄]
  apply smul_le_mass he ht hz
  intro s hs
  dsimp only [A,Function.comp_def]
  rw [heatCLM_eq_heat]
  exact (shifted_heat p k he hs.1 hs.2 _).trans (hb s hs)

end FoldExit.Deep
