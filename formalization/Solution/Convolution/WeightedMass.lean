module

public import Solution.Convolution.KernelMass

public section

/-! # Slow-time integral bounds for damped and undamped convolution estimates -/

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

lemma kernel_zero (ht : t ∈ Icc 0 T) (hf : Majorant T F) (he : 0 ≤ e) :
    kernel 0 (fun s => e*F s) t ≤ mass e T F := by
  simp only [kernel,neg_zero,zero_mul,Real.exp_zero,one_mul,intervalIntegral.integral_const_mul,mass]
  have hi := ((hf.smaller ht.2).integrable ht.1)
  have hj : IntervalIntegrable F volume t T :=
    (hf.cont.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.2
    fun s hs => hf.nn s ⟨ht.1.trans hs.1,hs.2⟩)) he

lemma mass_primitive (ht : 0 ≤ T) (he : 0 ≤ e) (hf : Majorant T F) :
    mass e T (kernel 0 (fun s => e*F s)) ≤ (e*T)*mass e T F := by
  have h := mass_mono he ht ((hf.left he).conv ht 0)
    (show Majorant T (fun _ => mass e T F) from ⟨continuousOn_const,fun _ _ => mass_nn he ht hf⟩)
    (fun _ hs => kernel_zero hs hf he)
  refine h.trans_eq ?_
  rw [mass,intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_assoc]

lemma fast_mass (ht : 0 ≤ T) (he : 0 ≤ e) (hγ : 0 < γ) (hm : 0 < M)
    (hl : 0 ≤ L) (hu : Majorant T U₁) (hv : Majorant T V₁)
    (hf : Majorant T F) (hf' : Majorant T F₁)
    (h : ∀ t ∈ Icc 0 T, U₁ t ≤ kernel γ (fun s => γ/2*U₁ s + L*V₁ s + F s) t + kernel M F₁ t) :
    mass e T U₁ ≤ 2/γ*(L*mass e T V₁+mass e T F) + 2*(mass e T F₁/M) := by
  have h₁ := hu.left (half_pos hγ).le
  have h₂ := hv.left hl
  have h₃ := (h₁.plus h₂).plus hf
  have hh := mass_mono he ht hu ((h₃.conv ht γ).plus (hf'.conv ht M)) h
  rw [mass_add _ ht (h₃.conv ht γ) (hf'.conv ht M)] at hh
  have hi := hh.trans (add_le_add (mass_kernel he ht h₃ hγ) (mass_kernel he ht hf' hm))
  rw [mass_add _ ht (h₁.plus h₂) hf,mass_add _ ht h₁ h₂,mass_left,mass_left] at hi
  rw [← sub_le_iff_le_add,le_div_iff₀ hγ] at hi
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ hγ]
  linarith only [hi]

lemma slow_mass (ht : 0 ≤ T) (he : 0 < e) (hm : 0 < M) (hl : 0 ≤ L)
    (ha : 0 ≤ a) (hu : Majorant T U₁) (hv : Majorant T V₁)
    (hg : Majorant T G) (hg' : Majorant T G₁)
    (h : ∀ t ∈ Icc 0 T, V₁ t ≤ kernel 0 (fun s => e*(L*(a*U₁ s + V₁ s) + G s)) t +
      kernel (M*e) (fun s => e*G₁ s) t) :
    mass e T V₁ ≤ (e*T)*(L*(a*mass e T U₁+mass e T V₁)+mass e T G) + mass e T G₁/M := by
  have h₁ := (hu.left ha).plus hv
  have h₂ := (h₁.left hl).plus hg
  have h₃ := (h₂.left he.le).conv ht 0
  have h₄ := (hg'.left he.le).conv ht (M*e)
  have hh := mass_mono he.le ht hv (h₃.plus h₄) h
  rw [mass_add _ ht h₃ h₄] at hh
  refine hh.trans (add_le_add ((mass_primitive ht he.le h₂).trans_eq ?_)
    ((mass_kernel he.le ht (hg'.left he.le) (mul_pos hm he)).trans_eq ?_))
  · rw [mass_add _ ht (h₁.left hl) hg,mass_left,mass_add _ ht (hu.left ha) hv,mass_left]
  rw [mass_left]
  field_simp

end FoldExit.Convolution
