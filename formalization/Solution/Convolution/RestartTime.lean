module

public import Solution.Convolution.MassAbsorption

public section

/-! # A simultaneous restart time for the two errors -/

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

lemma choose_time (he : 0 < e) (h : Majorant T F) (ha : 0 ≤ a) (hb : a < b) (ht : b ≤ T) :
    ∃ s ∈ Icc a b, e*(b-a)*F s ≤ mass e T F := by
  have hc := h.cont.mono (Icc_subset_Icc ha ht)
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.le) hc
  have hh := intervalIntegral.integral_mono_on hb.le
    (intervalIntegrable_const (c:=F s)) (hc.intervalIntegrable_of_Icc (μ:=volume) hb.le)
    (fun t h' => hm h')
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  have hi := intervalIntegral.integral_mono_interval ha hb.le ht
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t h' => h.nn t (Ioc_subset_Icc_self h'))
    (h.integrable (ha.trans (hb.le.trans ht)))
  exact ⟨s,hs,by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hh.trans hi) he.le⟩

theorem simultaneous_time (h : Coupled T e γ L a M U₁ V₁ F F₁ G G₁) (ht : 0 < T)
    (hT : e*T ≤ 1) (hs : e*T*L*(coupling γ L+1) ≤ 1/2) :
    ∃ s ∈ Icc (T/4) (T/2), a*U₁ s + V₁ s ≤
      (4*(3*coupling γ L+2)/(e*T))*forcingMass e T a M F F₁ G G₁ := by
  obtain ⟨s,hs',h₁⟩ := choose_time h.slow ((h.u.left h.feedback.1).plus h.v)
    (by positivity : 0 ≤ T/4) (by linarith : T/4 < T/2) (half_le_self ht.le)
  have he := h.slow
  refine ⟨s,hs',?_⟩
  have hh := h₁.trans (coupled_mass h hT hs)
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos he ht)]
  linarith only [hh]

end FoldExit.Convolution
