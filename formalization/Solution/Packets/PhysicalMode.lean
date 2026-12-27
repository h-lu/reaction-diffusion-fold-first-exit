module

public import Solution.Detection.WitnessTransfer

@[expose] public section

/-! # Physical modes and the two omitted coefficients -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Packets
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
open FoldExit.SmoothInput
variable {D₁ : Box} {τ : ℕ → ℝ}
open FoldExit.Homogeneous FoldExit.Dual
variable {A D L : ℝ} {f f' : ℝ → X} {ι : Type} {l₀ : Filter ι}

def tone (p : Model) (n : ℕ) := Real.sqrt (q p n) • axis n

def packet (p : Model) (n j : ℕ) (a b : ℝ) := a • tone p n + b • tone p (n+j)

lemma tone_value (p : Model) (n : ℕ) (x : ℝ) : value p (tone p n) x = mode p n x := by
  rw [tone,value_smul,axis_value,mul_div_cancel₀ _ (Real.sqrt_pos.mpr (q_pos p n)).ne']

lemma packet_value (hl : 0 < p.L) (n j : ℕ) (a b x : ℝ) :
    value p (packet p n j a b) x = a * mode p n x + b * mode p (n+j) x := by
  rw [packet,value_add hl,value_smul,value_smul,tone_value,tone_value]

lemma tone_coef (p : Model) (a : ℝ) (n k : ℕ) :
    coef p (a • tone p n) k = if k=n then a else 0 := by
  simp only [tone,coef,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply]
  split
  · subst k
    rw [mul_one,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (q_pos p n)).ne']
  simp

lemma wave_down (hh : 1 ≤ p.h) :
    down p (wave p H n j α) = height p H n α • packet p n j 1 1 := by
  ext k
  refine (div_left_inj₀ (Real.sqrt_pos.mpr (q_pos p k)).ne').mp ?_
  change coef p (down p (wave p H n j α)) k = _
  rw [pair_coeff hh,packet,one_smul,one_smul,smul_add,lp.coeFn_add,Pi.add_apply,add_div]
  exact congrArg₂ (· + ·) (tone_coef _ _ _ _).symm (tone_coef _ _ _ _).symm

lemma lower_tone (p : Model) (n k : ℕ) :
    lower p k (tone p n) = (Real.sqrt (q p n) / Real.sqrt (q p n ^ k)) • axis n := by
  ext i
  simp only [lower_apply,tone,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,axis_apply]
  split
  · subst i; simp
  simp

lemma lower_tone_one (p : Model) (n : ℕ) : lower p 1 (tone p n) = axis n := by
  rw [lower_tone,pow_one,div_self (Real.sqrt_pos.mpr (q_pos p n)).ne',one_smul]

lemma lower_tone_two (p : Model) (n : ℕ) :
    lower p 2 (tone p n) = (Real.sqrt (q p n))⁻¹ • axis n := by
  rw [lower_tone,Real.sqrt_sq (q_pos p n).le]
  congr 1
  rw [div_eq_iff (q_pos p n).ne',inv_mul_eq_div,eq_div_iff (Real.sqrt_pos.mpr (q_pos p n)).ne',
    Real.mul_self_sqrt (q_pos p n).le]

lemma tone_decay (hl : 0 < p.L) :
    Tendsto (fun n => lower p 2 (tone p n)) atTop (𝓝 0) := by
  have hq : Tendsto (q p) atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_left zero_le_one) (Curvature.frequency_limit hl)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [lower_tone_two,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _),axis_norm,mul_one]
  exact (Real.tendsto_sqrt_atTop.comp hq).inv_tendsto_atTop

end FoldExit.Packets
