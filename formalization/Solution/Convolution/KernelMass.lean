module

public import Solution.Dual.LinearError

@[expose] public section

/-! # Nonnegative source terms in slow-time integral estimates -/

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

structure Majorant (T : ℝ) (F : ℝ → ℝ) : Prop where
  cont : ContinuousOn F (Icc 0 T)
  nn : ∀ t ∈ Icc 0 T, 0 ≤ F t

def mass (e T : ℝ) (F : ℝ → ℝ) := e * ∫ t in (0:ℝ)..T, F t
def kernel (γ : ℝ) (F : ℝ → ℝ) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, Real.exp (-γ*(t-s))*F s

lemma Majorant.plus (h : Majorant T F) (h' : Majorant T G) :
    Majorant T (fun s => F s + G s) :=
  ⟨h.cont.add h'.cont,fun s hs => add_nonneg (h.nn s hs) (h'.nn s hs)⟩

lemma Majorant.times (h : Majorant T F) (h' : Majorant T G) :
    Majorant T (fun s => F s * G s) :=
  ⟨h.cont.mul h'.cont,fun s hs => mul_nonneg (h.nn s hs) (h'.nn s hs)⟩

lemma Majorant.left (h : Majorant T F) (hc : 0 ≤ C) : Majorant T (fun s => C*F s) :=
  ⟨h.cont.const_mul C,fun s hs => mul_nonneg hc (h.nn s hs)⟩

lemma Majorant.integrable (h : Majorant T F) (ht : 0 ≤ T) :
    IntervalIntegrable F volume 0 T := h.cont.intervalIntegrable_of_Icc ht

lemma Majorant.smaller (h : Majorant T F) (ht : t ≤ T) : Majorant t F :=
  ⟨h.cont.mono (Icc_subset_Icc_right ht),fun s hs => h.nn s ⟨hs.1,hs.2.trans ht⟩⟩

lemma Majorant.conv (h : Majorant T F) (ht : 0 ≤ T) (γ : ℝ) :
    Majorant T (kernel γ F) := by
  constructor
  · have he : kernel γ F = fun t => Real.exp (-γ*t) *
        ∫ s in (0:ℝ)..t, Real.exp (γ*s)*F s := by
      funext t
      rw [FoldExit.Convolution.kernel,← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [← mul_assoc,← Real.exp_add,show -γ*t+γ*s = -γ*(t-s) by ring]
    rw [he]
    have hc := ((show Continuous (fun s => Real.exp (γ*s)) by fun_prop).continuousOn.mul h.cont)
    have hi := intervalIntegral.continuousOn_primitive_interval (μ:=volume)
      (show IntegrableOn (fun s => Real.exp (γ*s)*F s) (uIcc 0 T) volume by
        rw [uIcc_of_le ht]; exact hc.integrableOn_Icc)
    rw [uIcc_of_le ht] at hi
    exact (show Continuous (fun s => Real.exp (-γ*s)) by fun_prop).continuousOn.mul hi
  intro t h'
  exact intervalIntegral.integral_nonneg h'.1 fun s hs =>
    mul_nonneg (Real.exp_pos _).le (h.nn _ ⟨hs.1,hs.2.trans h'.2⟩)

lemma mass_nn (he : 0 ≤ e) (ht : 0 ≤ T) (h : Majorant T F) : 0 ≤ mass e T F :=
  mul_nonneg he (intervalIntegral.integral_nonneg ht h.nn)

lemma mass_mono (he : 0 ≤ e) (ht : 0 ≤ T) (hf : Majorant T F) (hg : Majorant T G)
    (h : ∀ t ∈ Icc 0 T, F t ≤ G t) : mass e T F ≤ mass e T G :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht (hf.integrable ht)
    (hg.integrable ht) h) he

lemma mass_add (e : ℝ) (ht : 0 ≤ T) (hf : Majorant T F) (hg : Majorant T G) :
    mass e T (fun s => F s+G s) = mass e T F + mass e T G := by
  rw [mass,intervalIntegral.integral_add (hf.integrable ht) (hg.integrable ht),mul_add]
  rfl

lemma mass_left (e T c : ℝ) (F : ℝ → ℝ) :
    mass e T (fun s => c*F s) = c*mass e T F := by
  rw [mass,intervalIntegral.integral_const_mul,mass,mul_left_comm]

lemma mass_kernel (he : 0 ≤ e) (ht : 0 ≤ T) (hf : Majorant T F) (hγ : 0 < γ) :
    mass e T (kernel γ F) ≤ mass e T F / γ := by
  rw [le_div_iff₀' hγ,mass,mass,mul_left_comm γ]
  exact mul_le_mul_of_nonneg_left
    (integral_exp_conv_le ht hf.cont hf.nn _ (right_mem_Icc.mpr ht)) he

end FoldExit.Convolution
