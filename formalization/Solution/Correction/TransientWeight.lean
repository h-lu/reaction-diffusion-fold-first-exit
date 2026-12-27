module

public import Solution.Correction.PatchMultiplier

@[expose] public section

/-! # Exponential bounds for a shifted mild equation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}

def fall (γ t : ℝ) := Real.exp (-(γ/2)*t)

lemma fall_pos (γ t : ℝ) : 0 < fall γ t := Real.exp_pos _

lemma fall_mono (hγ : 0 < γ) (hst : s ≤ t) : fall γ t ≤ fall γ s :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr (half_pos hγ).le))

lemma fall_integral (hγ : 0 < γ) (t : ℝ) :
    ∫ s in (0:ℝ)..t, fall γ (t-s) ≤ 2/γ := by
  rw [intervalIntegral.integral_comp_sub_left (fall γ) t,sub_self,sub_zero]
  exact (int_exp_neg_le (half_pos hγ)).trans_eq (by ring)

lemma shifted_decay (hγ : 0 < γ) (ha : 0 ≤ A)
    (hm : mild p n 1 0 (Icc 0 T) w V U) (hc : ContinuousOn V (Icc 0 T))
    (hb : ∀ s ∈ Icc 0 T, ‖V s-(-γ) • U s‖ ≤ fall γ s*A) (ht : t ∈ Icc 0 T) :
    ‖U t‖ ≤ fall γ t*(‖w‖+2/γ*A) := by
  rw [mild_shift (m := -γ) (ht.1.trans ht.2) hm hc t ht,sub_zero,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [hγ]) ht.1)) (norm_heat_le _ ht.1 _) (norm_nonneg _) (fall_pos _ _).le
  have hf := fall_pos γ t
  calc
    _ ≤ ∫ s in (0:ℝ)..t, fall γ (t-s)*(fall γ t*A) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ ?_)
        ((show Continuous (fun s => fall γ (t-s)*(fall γ t*A)) by unfold fall; fun_prop).intervalIntegrable _ _)
      intro s hs
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_mul_of_nonneg_left ((norm_heat_le p (sub_nonneg.mpr hs.2) _).trans
        (hb s ⟨hs.1.le,hs.2.trans ht.2⟩)) (Real.exp_pos _).le).trans_eq ?_
      rw [fall,fall,fall,← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      rw [intervalIntegral.integral_mul_const]
      exact (mul_le_mul_of_nonneg_right (fall_integral hγ t) (by positivity : 0 ≤ fall γ t*A)).trans_eq
        (by ring)

lemma half_improvement {P : ℝ → Prop} (h : ∃ D, 0 ≤ D ∧ P D)
    (hK : 0 ≤ K) (hi : ∀ D, 0 ≤ D → P D → P (K+D/2))
    (hc : ∀ D, (∀ ε > (0:ℝ), ∃ d, P d ∧ d < D+ε) → P D) : P (2*K) := by
  let S := {D : ℝ | 0 ≤ D ∧ P D}
  have hn : S.Nonempty := h
  have hb : BddBelow S := ⟨0,fun _ hd => hd.1⟩
  have he : P (sInf S) := by
    apply hc
    intro ε hε
    obtain ⟨d,hd,hd'⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf S) hε)
    exact ⟨d,hd.2,hd'⟩
  have hp : 0 ≤ sInf S := le_csInf hn fun _ hd => hd.1
  have hh : sInf S ≤ K+sInf S/2 := csInf_le hb ⟨by positivity,hi _ hp he⟩
  exact hc _ fun ε hε => ⟨_,he,by linarith only [hh,hε]⟩

end FoldExit.Correction
