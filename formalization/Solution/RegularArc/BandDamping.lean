module

public import Solution.RegularArc.FrozenRate

public section

/-! # Uniform relaxation in a left-hand band of the slow clock -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.RegularArc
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

lemma scalar_forcing (hs : s ≤ t) (hc : c < 0) (hd : 0 ≤ D)
    (hu : ContinuousOn α (Icc s t)) (hf : ∀ x ∈ Ioc s t, ∃ b,
      HasDerivWithinAt α b (Iic x) x ∧ |b-c*α x| ≤ D) :
    |α t| ≤ Real.exp (c*(t-s))*|α s|+D/(-c) := by
  have hh := moving_barrier (q:=fun _ => (0:ℝ)) hs (neg_pos.mpr hc) hd le_rfl hu
    continuousOn_const (fun _ _ => Eventually.of_forall fun _ => by simp) (by
      intro x hx
      obtain ⟨b,hb,hv⟩ := hf x hx
      refine ⟨_,hb,?_⟩
      rw [sub_zero,Real.norm_eq_abs,sq_abs,Real.inner_apply]
      have hg : (b-c*α x)*α x ≤ D*|α x| := (le_abs_self ((b-c*α x)*α x)).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg _))
      linarith only [hg])
  simpa only [sub_zero,Real.norm_eq_abs,add_zero,neg_neg] using hh

lemma band_damping {Y : ℕ → ℝ → ℝ} (P : Fine e g) (hs : τ < S) (hc : c < 0)
    (hb : ∀ᶠ i in atTop, ContinuousOn (Y i) (Icc (τ/e i) (S/e i)) ∧
      ∀ t ∈ Icc (τ/e i) (S/e i), |Y i t| ≤ C)
    (hf : ∀ γ > (0:ℝ), ∀ᶠ u in regularBand hs e, ∃ b,
      HasDerivWithinAt (Y u.1) b (Iic u.2) u.2 ∧ |b-c*Y u.1 u.2| ≤ γ) :
    Tendsto (fun i => Y i (S/e i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro γ hγ
  have hp := neg_pos.mpr hc
  have hδ := mul_pos (half_pos hγ) hp
  obtain ⟨t,ht,h₀⟩ := (eventually_band hs P.positive).mp (hf _ hδ)
  have hx := (Relaxation.exp_limit (mul_pos hp (sub_pos.mpr ht.2)) P.eps).mul_const C
  rw [zero_mul] at hx
  filter_upwards [P.positive,hb,h₀,hx.eventually (gt_mem_nhds (half_pos hγ))] with i he hi h₁ h₂
  have ht₁ := div_le_div_of_nonneg_right ht.1.le he.le
  have ht₂ := div_le_div_of_nonneg_right ht.2.le he.le
  have hh := scalar_forcing ht₂ hc hδ.le (hi.1.mono (Icc_subset_Icc_left ht₁))
    (fun x hx => h₁ x (Ioc_subset_Icc_self hx))
  rw [Real.dist_eq,sub_zero]
  refine hh.trans_lt ?_
  rw [← sub_div,← mul_div_assoc,show c*(S-t)/e i = -(-c*(S-t)/e i) by ring,
    mul_div_cancel_right₀ _ hp.ne']
  exact (add_lt_add_of_lt_of_le ((mul_le_mul_of_nonneg_left (hi.2 _ ⟨ht₁,ht₂⟩)
    (Real.exp_pos _).le).trans_lt h₂) le_rfl).trans_eq (add_halves _)

end FoldExit.RegularArc
