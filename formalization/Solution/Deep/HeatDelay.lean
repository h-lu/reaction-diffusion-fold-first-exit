module

public import Solution.Deep.DeepCoupling

@[expose] public section

/-! # Two derivatives pay for translation of a heat multiplier -/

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

lemma delayed (p : Model) (ht : 0 ≤ t) (u : X) :
    ‖heat p t (lower p 2 u) - lower p 2 u‖ ≤ t * ‖u‖ := by
  conv_rhs => rw [← Real.norm_of_nonneg ht,← norm_smul]
  apply Analytic.compare_norm
  intro j
  rw [lp.coeFn_sub,Pi.sub_apply,heat_apply p _ ht,lower_apply,Real.sqrt_sq (q_pos p j).le,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,← sub_one_mul,abs_mul,abs_div,abs_mul,
    abs_of_nonneg ht,abs_of_pos (q_pos p j),← mul_div_assoc,mul_comm _ |u j|,
    mul_div_assoc,mul_comm t]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mu_nonneg p j)) ht)
  rw [abs_of_nonpos (sub_nonpos.mpr he),div_le_iff₀ (q_pos p j),q]
  linarith only [ht,Real.add_one_le_exp (-μ p j*t)]

lemma shifted_heat (p : Model) (k : ℕ) (he : 0 ≤ ε) (hs : 0 ≤ s) (ht : s ≤ t) (u : X) :
    ‖lower p (2+k) (heat p (ε*(t-s)) u) - heat p (ε*t) (lower p (2+k) u)‖ ≤
      ε*s * ‖lower p k u‖ := by
  have h₁ := mul_nonneg he hs
  have h₂ := mul_nonneg he (sub_nonneg.mpr ht)
  rw [lower_heat p _ h₂,lower_add,show ε*t = ε*(t-s) + ε*s by ring,heat_add p h₂ h₁]
  exact (heat_difference p h₂ _ _).trans ((norm_sub_rev _ _).trans_le (delayed p h₁ _))

def advance (p : Model) (ε : ℝ) (f : ℝ → X) (t : ℝ) :=
  ε • ∫ s in (0:ℝ)..t, heat p (ε*(t-s)) (f s)

lemma heat_integrable (he : 0 ≤ ε) (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (p : Model) :
    IntervalIntegrable (fun s => heat p (ε*(t-s)) (f s)) volume 0 t :=
  (continuousOn_heat_apply_pair p (A:=Icc 0 t) (s:=fun s => ε*(t-s)) (by fun_prop)
    (fun _ hs => mul_nonneg he (sub_nonneg.mpr hs.2))
    (hf.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1

lemma advance_lower (p : Model) (k : ℕ) (he : 0 ≤ ε)
    (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    lower p k (advance p ε f t) =
      ε • ∫ s in (0:ℝ)..t, lower p k (heat p (ε*(t-s)) (f s)) := by
  rw [advance,map_smul,← (lower p k).intervalIntegral_comp_comm (heat_integrable he hf ht p)]

end FoldExit.Deep
