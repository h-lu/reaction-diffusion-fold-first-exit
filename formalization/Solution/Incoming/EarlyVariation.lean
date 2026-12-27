module

public import Solution.Incoming.UniformVariation

@[expose] public section

/-! # Linear variation on the entrance strip -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {n : ℕ}
    {b c σ t L K M : ℝ} {z : Contact} {w I : X} {B : Box} {P f : ℝ → X}

lemma free_evolution (p : Model) (t : ℝ) (hi : proj n I = I) :
    mild p n 1 0 (Icc 0 t) I (fun _ => 0) (fun s => heat p s I) := by
  have hz : ∀ r, heat p r 0 = 0 := fun r =>
    (show heat p r 0 = heat p 0 0 by simp [heat]).trans (heat_zero p 0)
  refine ⟨heat_zero p I,continuousOn_heat_apply_pair p continuousOn_id
    (fun _ hx => hx.1) continuousOn_const,?_⟩
  intro s hs
  simp only [hz,one_mul,sub_zero,← heat_proj_comm p n hs.1,hi,
    intervalIntegral.integral_zero,add_zero]
  exact ⟨trivial,intervalIntegrable_const,trivial⟩

def earlySlope (L K M : ℝ) := Real.exp L * (L*M+K)

lemma initial_variation_difference (ht : t ∈ Icc (0:ℝ) 1)
    (hL : 0 < L) (hK : 0 ≤ K) (hI : ‖I‖ ≤ M)
    (hm : mild p n 1 0 (Icc 0 t) I f P)
    (hf : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ L * ‖P s‖ + K) :
    ‖P t - heat p t I‖ ≤ earlySlope L K M * t := by
  have hi := (hm.2.2 0 (left_mem_Icc.mpr ht.1)).1
  rw [hm.1] at hi
  have hM := (norm_nonneg _).trans hI
  have h := mild_stability ht.1 hL (show 0 ≤ L*M+K by positivity) hm
    (free_evolution p t hi)
  have hb : ∀ s ∈ Icc 0 t, ‖f s - (0:X)‖ ≤ L*M+K + L * ‖P s-heat p s I‖ := by
    intro s hs
    rw [sub_zero]
    have h₁ := norm_sub_norm_le (P s) (heat p s I)
    have h₂ := (norm_heat_le p hs.1 I).trans hI
    have h₃ := mul_le_mul_of_nonneg_left
      (show ‖P s‖ ≤ M + ‖P s-heat p s I‖ by linarith only [h₁,h₂]) hL.le
    linarith only [h₃,hf s hs]
  refine (h hb t (right_mem_Icc.mpr ht.1)).trans ?_
  have h₀ := ht.1
  have h₁ := Real.exp_le_exp.mpr (mul_le_of_le_one_right hL.le ht.2)
  exact (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ t*(L*M+K) by positivity)).trans_eq (by
    unfold earlySlope
    ring)

def variationSource (ip : IncomingParams p) (n : ℕ) (z : Contact) (P : ℝ → X) (t : ℝ) :=
  fderiv ℝ (slow p n (buildChart ip.rp.fc n)) (z.path t) (P t) +
    incomingK ip.rp.fc n (z.path t)

def earlyCost (A : OperatorWindow ip) (b M : ℝ) :=
  earlySlope (A.linear / Real.sqrt b) (A.Kbound / b) M

lemma ReducedWindow.early_variation (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (A : OperatorWindow ip)
    (hb : b ∈ Ioo 0 ip.rp.b_max)
    (hm : mild p n 1 0 (Ico 0 z.T) I (variationSource ip n z P) P)
    (hi : ‖I‖ ≤ M) (ht : t ∈ Icc 0 (b/2)) :
    ‖P t - heat p t I‖ ≤ earlyCost A b M*t := by
  have ht' : t < z.T := by linarith only [ht.2,h.lo,hb.1]
  have hsub : Icc 0 t ⊆ Ico 0 z.T := fun s hs => ⟨hs.1,hs.2.trans_lt ht'⟩
  have ht₁ : t ≤ 1 := by linarith only [ht.2,hb.2,ip.rp.hb_max_one]
  refine initial_variation_difference ⟨ht.1,ht₁⟩
    (div_pos A.linear_pos (Real.sqrt_pos.mpr hb.1)) (div_pos A.Kbound_pos hb.1).le hi
    (mild_mono hm hsub) ?_
  intro s hs
  exact h.initial_source hc A hb s ⟨hs.1,hs.2.trans ht.2⟩ (hm.2.2 s (hsub hs)).1

end FoldExit.Incoming
