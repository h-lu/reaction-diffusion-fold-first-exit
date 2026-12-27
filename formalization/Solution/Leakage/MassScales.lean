module

public import Solution.Leakage.ActualRemainders

@[expose] public section

/-! # Integrated size of the two tail profiles -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Leakage
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}
open FoldExit.Dual
variable {F G H U₁ V₁ F₁ G₁ : ℝ → ℝ} {σ τ η₀ : ℝ}
open FoldExit.Convolution
variable {P : ℝ × ℝ → Prop} {B₁ B₂ A₁ A₂ : ℝ}
variable {i₁ i₂ : Kind}
variable {I : Branch}

def gap (p : Model) (n : ℕ) := (q p n)⁻¹

lemma gap_pos (p : Model) (n : ℕ) : 0 < gap p n := inv_pos.mpr (q_pos _ _)
lemma gap_one (p : Model) (n : ℕ) : gap p n ≤ 1 := inv_le_one_of_one_le₀ (q_ge_one _ _)

structure Large (p : Model) (n : ℕ) : Prop where
  two : 2 ≤ n
  full : 1 ≤ μ p n
  half : 0 < μ p (n/2)
  inv : 1/μ p n ≤ 2*gap p n
  invHalf : 1/μ p (n/2) ≤ 18*gap p n

lemma mu_half_bound (p : Model) (hn : 2 ≤ n) : μ p n ≤ 9*μ p (n/2) := by
  have hh := mu_mono p (show n ≤ 3*(n/2) by omega)
  refine hh.trans_eq ?_
  unfold μ
  push_cast
  ring

lemma large_eventually (hL : 0 < p.L) : ∀ᶠ n in atTop, Large p n := by
  obtain ⟨N,_,h⟩ := Wave.mu_large hL 1
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop N] with n hn hN
  have hp := mu_pos hL (show 0 < n/2 by omega)
  have hq := q_pos p n
  have hm := h n hN
  refine ⟨hn,hm,hp,?_,?_⟩
  · rw [gap,← div_eq_mul_inv,div_le_div_iff₀ (one_pos.trans_le hm) hq,q]
    linarith only [hm]
  rw [gap,← div_eq_mul_inv,div_le_div_iff₀ hp hq,q]
  linarith only [hm,mu_half_bound p hn]

def slowWeight (p : Model) (n : ℕ) (e t : ℝ) := decay p n 2 (e*t)

lemma mass_decay (hm : 0 < μ p n) (he : 0 < e) (ht : 0 ≤ T) :
    mass e T (slowWeight p n e) ≤ 1/μ p n := by
  have hi := (majorant_decay p n 2 he.le T).integrable ht
  let f (t : ℝ) := -(1+μ p n*(e*t))⁻¹/(μ p n*e)
  have hd : (∫ t in (0:ℝ)..T, decay p n 2 (e*t)) = f T - f 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    intro t h'
    rw [uIcc_of_le ht] at h'
    have hp : 0 < 1+μ p n*(e*t) := by have := h'.1; positivity
    refine ((((((hasDerivAt_id' t).const_mul e).const_mul (μ p n)).const_add 1).inv
      hp.ne').neg.div_const _).congr_deriv ?_
    rw [decay,inv_pow]
    field_simp
  unfold slowWeight
  rw [mass,hd]
  have h₁ : f T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (by positivity)
  refine (mul_le_mul_of_nonneg_left (sub_le_sub h₁ (le_refl (f 0))) he.le).trans_eq ?_
  simp only [f,mul_zero,add_zero,inv_one,zero_sub,neg_div,neg_neg]
  field_simp

lemma mass_free (hm : 0 < μ p n) (he : 0 ≤ e) (T : ℝ) :
    mass e T (fun t => Real.exp (-μ p n*(t/2))) ≤ 2*e*(1/μ p n) := by
  rw [mass]
  simp_rw [show ∀ t, -μ p n*(t/2) = -(μ p n/2)*t by intro; ring]
  exact (mul_le_mul_of_nonneg_left (int_exp_neg_le (t:=T) (half_pos hm)) he).trans_eq (by ring)

end FoldExit.Leakage
