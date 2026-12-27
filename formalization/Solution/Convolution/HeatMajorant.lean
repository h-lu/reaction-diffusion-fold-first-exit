module

public import Solution.Convolution.RestartTime

public section

/-! # Two convolution kernels for each retained equation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Convolution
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

lemma kernel_int (ht : t ∈ Icc 0 T) (hc : Majorant T F) (γ : ℝ) :
    IntervalIntegrable (fun s => Real.exp (-γ*(t-s))*F s) volume 0 t :=
  ((show Continuous (fun s => Real.exp (-γ*(t-s))) by fun_prop).continuousOn.mul
    (hc.smaller ht.2).cont).intervalIntegrable_of_Icc ht.1

lemma double_kernel (ht : t ∈ Icc 0 T) (hf : Majorant T F) (hg : Majorant T G)
    (hb : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ Real.exp (-γ*(t-s))*F s + Real.exp (-M*(t-s))*G s) :
    ‖∫ s in (0:ℝ)..t, f s‖ ≤ kernel γ F t + kernel M G t := by
  rw [kernel,kernel,← intervalIntegral.integral_add (kernel_int ht hf γ) (kernel_int ht hg M)]
  exact intervalIntegral.norm_integral_le_of_norm_le ht.1
    (ae_of_all _ fun s hs => hb s (Ioc_subset_Icc_self hs))
    ((kernel_int ht hf γ).add (kernel_int ht hg M))

lemma fast_volterra (ht : t ∈ Icc 0 T) (hγ : 0 ≤ γ)
    (h : mild p n 1 0 (Icc 0 T) 0 f u) (hc : ContinuousOn f (Icc 0 T))
    (hf : Majorant T F) (hg : Majorant T G)
    (hb : ∀ s ∈ Icc 0 t, ‖lower p j (heat p (t-s) (f s - (-γ) • u s))‖ ≤
      F s + Real.exp (-M*(t-s))*G s) :
    ‖lower p j (u t)‖ ≤ kernel γ F t + kernel M G t := by
  have hy := lower_mild zero_le_one h j
  rw [map_zero] at hy
  have hh := mild_shift (m:=-γ) (ht.1.trans ht.2) hy
    ((lower p j).continuous.comp_continuousOn hc) t ht
  rw [← heatCLM_eq_heat p _ (sub_nonneg.mpr ht.1),map_zero,smul_zero,zero_add] at hh
  rw [hh]
  refine double_kernel ht hf hg ?_
  intro s hs
  have hp := sub_nonneg.mpr hs.2
  have h₁ := hb s hs
  rw [lower_heat _ _ hp,map_sub,map_smul] at h₁
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hn := mul_nonneg (Real.exp_pos (-M*(t-s))).le (hg.nn s ⟨hs.1,hs.2.trans ht.2⟩)
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) hp)
  refine (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left hn he)

lemma slow_volterra (ht : t ∈ Icc 0 T) (he : 0 ≤ e)
    (h : mild p n e 0 (Icc 0 T) 0 (fun s => e • f s) u)
    (hf : Majorant T F) (hg : Majorant T G)
    (hb : ∀ s ∈ Icc 0 t, ‖lower p j (heat p (e*(t-s)) (f s))‖ ≤
      F s + Real.exp (-M*(e*(t-s)))*G s) :
    ‖lower p j (u t)‖ ≤ kernel 0 (fun s => e*F s) t + kernel (M*e) (fun s => e*G s) t := by
  have hh := ((lower_mild he h j).2.2 t ht).2.2
  dsimp only at hh
  rw [map_zero,← heatCLM_eq_heat p _ (mul_nonneg he (sub_nonneg.mpr ht.1)),map_zero,zero_add] at hh
  rw [hh]
  refine double_kernel ht (hf.left he) (hg.left he) ?_
  intro s hs
  have hp := mul_nonneg he (sub_nonneg.mpr hs.2)
  rw [map_smul,← heatCLM_eq_heat _ _ hp,map_smul,heatCLM_eq_heat,← lower_heat _ _ hp,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg he,neg_zero,zero_mul,Real.exp_zero,one_mul,
    ← neg_mul,mul_assoc (-M),mul_left_comm (Real.exp _)]
  exact (mul_le_mul_of_nonneg_left (hb _ hs) he).trans_eq (mul_add _ _ _)

end FoldExit.Convolution
