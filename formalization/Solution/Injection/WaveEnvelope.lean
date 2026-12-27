module

public import Solution.Injection.ResponseBounds

@[expose] public section

/-! # Free heat envelope at each negative Sobolev order -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Injection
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

def envelope (p : Model) (n : ℕ) (D A t : ℝ) := A * Real.exp (-(μ p n * D) * t)

lemma envelope_majorant (p : Model) (n : ℕ) (D T : ℝ) (ha : 0 ≤ A) :
    Majorant T (envelope p n D A) :=
  ⟨by unfold envelope; fun_prop,fun _ _ => mul_nonneg ha (Real.exp_pos _).le⟩

lemma envelope_le (p : Model) (n : ℕ) (hd : 0 ≤ D) (ha : 0 ≤ A) (ht : 0 ≤ t) :
    envelope p n D A t ≤ A :=
  mul_le_of_le_one_right ha (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (mu_nonneg _ _) hd)) ht))

lemma envelope_mass (hm : 0 < μ p n) (he : 0 < ε) (hd : 0 < D) (ha : 0 ≤ A) (T : ℝ) :
    mass ε T (envelope p n D A) ≤ ε * A / (μ p n * D) := by
  rw [mass]
  unfold envelope
  rw [intervalIntegral.integral_const_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (int_exp_neg_le (t:=T) (mul_pos hm hd))
    (mul_nonneg he.le ha)).trans_eq (by ring)

lemma omitted_heat (hd : 0 ≤ D) (ht : 0 ≤ t) (hp : proj n w = 0)
    (ha : ‖lower p k w‖ ≤ A) : ‖lower p k (heat p (D*t) w)‖ ≤ envelope p n D A t := by
  have h := norm_heat_tail_le p (mul_nonneg hd ht) n (lower p k w)
  rw [← lower_proj,hp,map_zero,sub_zero] at h
  rw [lower_heat p _ (mul_nonneg hd ht),envelope,← neg_mul,mul_assoc,mul_comm A]
  exact h.trans (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le)

lemma tone_negative (p : Model) (k n : ℕ) :
    ‖lower p (k+1) (tone p n)‖ = 1/Real.sqrt (q p n ^ k) := by
  have hp := q_pos p n
  rw [lower_tone,norm_smul,axis_norm,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity),
    pow_succ,Real.sqrt_mul (by positivity)]
  field_simp

lemma wave_negative (hh : 1 ≤ p.h) (ha : 0 ≤ α) (k : ℕ) :
    ‖lower p (k+1) (down p (wave p H n j α))‖ ≤ 2*height p H n α / Real.sqrt (q p n ^ k) := by
  have hp := q_pos p n
  have hh' : 0 ≤ height p H n α := by unfold height; positivity
  rw [wave_down hh,packet,one_smul,one_smul,map_smul,map_add,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hh']
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hh')
  rw [tone_negative,tone_negative]
  have hq := Real.sqrt_le_sqrt (pow_le_pow_left₀ hp.le (q_mono p (show n ≤ n+j by omega)) k)
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (one_div_le_one_div_of_le (by positivity) hq)) hh').trans_eq (by ring)

lemma wave_omitted (hh : 1 ≤ p.h) (hn : 0 < n) :
    proj n (down p (wave p H n j α)) = 0 := by
  have he := projected_wave (H:=H) (j:=j) (α:=α) hh hn 0
  simpa only [zero_add,← downCLM_eq_down hh,← projCLM_eq_proj,map_zero] using he

end FoldExit.Injection
