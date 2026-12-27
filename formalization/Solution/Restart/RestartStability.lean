module

public import Solution.Shift.SeedAlignment

public section

/-! # Restart the reduced stability estimate after a short slow interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Restart
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}
variable {N : ι → ℕ} {uT : ι → ℝ}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m} {y₀ : ℝ × X}
open FoldExit.Phase
variable {hS : S ∈ Ioo τ (contact p 0 m x).T}
open FoldExit.RegularArc
variable {ρ' τ' : ℝ} {R₁ : Linearized W (down p x.2)}
variable {ys : ℕ → Input}
open FoldExit.Shift

lemma restart_stable (hu : Member W u) (hv : Member W v)
    (hs : s ∈ Ico 0 (common m u v)) (ht : t ∈ Ico s (common m u v)) :
    ‖(orbit m u).path t-(orbit m v).path t‖ ≤
      growth (stabilityCost ip)*‖(orbit m u).path s-(orbit m v).path s‖ := by
  have H := common_control hu hv
  have hi := initial_segment (show t ∈ Ico 0 (common m u v) from ⟨hs.1.trans ht.1,ht.2⟩)
  have he := heat_gronwall ht.1 ht.2 ((sub_le_self _ hs.1).trans H.time.2) H.cost le_rfl
    (mild_restrict_right zero_le_one hs.1 ht.1 (mild_mono H.eqn hi))
    (fun x hx => ⟨_,H.bound x (hi ⟨hs.1.trans hx.1,hx.2⟩),by simp [spatial,coef]⟩)
  simpa only [mul_zero,add_zero,growth] using he

lemma resume_bound (hu : Member W u) (hv : Member W v)
    (hs : s ∈ Ico 0 (common m u v)) (ht : t ∈ Icc s (common m u v)) :
    ‖(orbit m u).path t-(orbit m v).path t‖ ≤
      growth (stabilityCost ip)*‖(orbit m u).path s-(orbit m v).path s‖ := by
  have hc := (hu.equation.2.1.mono (Icc_subset_Icc_right (min_le_left _ _))).sub
    (hv.equation.2.1.mono (Icc_subset_Icc_right (min_le_right _ _)))
  exact sob_zero.mp (extend_left (p:=p) (common_time hu hv).1 hs.2 hc
    (fun _ ht hx => sob_zero.mpr (restart_stable hu hv hs ⟨hx,ht.2⟩))
    ⟨hs.1.trans ht.1,ht.2⟩ ht.1)

lemma resume_ordered (hu : Member W u) (hv : Member W v)
    (hs : s ∈ Ico 0 (common m u v)) (he : (orbit m u).T ≤ (orbit m v).T) :
    (orbit m v).T-(orbit m u).T ≤ timeCost ip*‖(orbit m u).path s-(orbit m v).path s‖ := by
  have hz := ip.rp.fc.fb.hC_z_pos
  rcases he.eq_or_lt with ht|ht
  · rw [ht,sub_self]
    exact mul_nonneg (timeCost_pos ip).le (norm_nonneg _)
  have hx : (orbit m u).T ∈ Icc 0 (orbit m u).T := right_mem_Icc.mpr hu.time.1.le
  have hy : (orbit m u).T ∈ Ico 0 (orbit m v).T := ⟨hx.1,ht⟩
  have hd := resume_bound hu hv hs (t:=(orbit m u).T) ⟨hs.2.le.trans (min_le_left _ _),le_min le_rfl ht.le⟩
  have hf := height_lip ip.rp.fc 0 (hu.red.2.2.1 _ hx).1.2.2
    (hv.red.2.2.1 _ (Ico_subset_Icc_self hy)).1.2.2
  have hg := hf.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have hh : (graph ip).height ((orbit m u).path (orbit m u).T) = 0 := hu.red.2.2.2.2.2.1
  unfold graph at hh
  rw [hh,zero_sub,abs_neg] at hg
  have hc := hv.height hy
  unfold graph at hc
  unfold timeCost
  linarith only [hc,(le_abs_self _).trans hg]

lemma resume_time (hu : Member W u) (hv : Member W v)
    (hs : s ∈ Ico 0 (common m u v)) :
    |(orbit m u).T-(orbit m v).T| ≤ timeCost ip*‖(orbit m u).path s-(orbit m v).path s‖ := by
  rcases le_total (orbit m u).T (orbit m v).T with ht|ht
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)]
    exact resume_ordered hu hv hs ht
  rw [abs_of_nonneg (sub_nonneg.mpr ht),norm_sub_rev]
  exact resume_ordered hv hu (by rwa [common_eq]) ht

end FoldExit.Restart
