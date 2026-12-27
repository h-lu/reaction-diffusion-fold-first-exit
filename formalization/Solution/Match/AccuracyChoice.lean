module

public import Solution.Match.PairedEstimate

public section

/-! # Successive choices of matching accuracy, reference direction and phase -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Match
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
open FoldExit.Alignment
variable {o : ℝ → ℝ} {s' t' T' D' A' : ℝ}
open FoldExit.Restart
variable {y₁ y₂ G₁ G₂ V₁ V₂ : X} {Z₁ : ℝ → ℝ} {ζ κ₁ : ℝ}
variable {b₁ d₁ : ℝ}

lemma select_burst (hb : 0 < b₁) (hK : 0 < K) (hγ : 0 < γ) :
    ∃ ζ ∈ Ioc (0:ℝ) γ, burstCost b₁ K*ζ ≤ γ/2 := by
  have hh : 1 ≤ burstCost b₁ K := by
    unfold burstCost
    linarith only [div_pos hK hb]
  have hp := one_pos.trans_le hh
  refine ⟨γ/2/burstCost b₁ K,⟨by positivity,?_⟩, (mul_div_cancel₀ _ hp.ne').le⟩
  exact (div_le_self (half_pos hγ).le hh).trans (half_lt_self hγ).le

lemma select_phase (hb : 0 < b₁) (hK : 0 < K) (hA : 0 < A) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ ρ ∈ Ioo (0:ℝ) δ, speedCost b₁ K A*(2*ρ) ≤ γ/2 := by
  have hp := speed_pos hb hK hA
  obtain ⟨ρ,hρ,h₀⟩ := exists_between (lt_min hδ (div_pos (half_pos hγ) (mul_pos hp zero_lt_two)))
  rw [lt_min_iff] at h₀
  exact ⟨ρ,⟨hρ,h₀.1⟩,by rw [← mul_assoc]; exact (lt_div_iff₀'
    (mul_pos hp zero_lt_two)).mp h₀.2 |>.le⟩

lemma small_parameters (P : Fine e g) (hγ : 0 < γ) (hρ : 0 < ρ) (K ζ M C : ℝ) :
    ∀ᶠ i in atTop, 16*K*g i ≤ ρ/8*η (e i)^2 ∧
      e i*(ζ/η (e i)+M) ≤ γ ∧ e i*C ≤ γ := by
  have he := P.eps.mono_right nhdsWithin_le_nhds
  have h₁ := P.ratio.const_mul (16*K)
  have h₂ := (((eta_at_zero.comp P.eps).pow 2).mul_const ζ).add (he.mul_const M)
  have h₃ := he.mul_const C
  simp only [Function.comp_def,mul_zero,zero_mul,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true] at h₁ h₂ h₃
  filter_upwards [P.positive,h₁.eventually (gt_mem_nhds (by positivity : 0 < ρ/8)),
    h₂.eventually (gt_mem_nhds hγ),h₃.eventually (gt_mem_nhds hγ)] with i hi ha hb hc
  rw [← mul_div_assoc] at ha
  have hp := eta_positive hi
  refine ⟨(div_le_iff₀ (sq_pos_of_pos hp)).mp ha.le,?_,hc.le⟩
  rw [mul_add,show e i*(ζ/η (e i)) = η (e i)^2*ζ by
    rw [← mul_div_assoc,div_eq_iff hp.ne']
    linear_combination -ζ * eta_cube hi]
  exact hb.le

lemma denormalize (hσ : 0 < σ) (hu : ‖σ⁻¹ • u‖ ≤ C) : ‖u‖ ≤ C*σ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hσ),← div_eq_inv_mul] at hu
  exact (div_le_iff₀ hσ).mp hu

lemma raw_errors (he : 0 < ε) (hσ : 0 < σ) (hu : η ε*‖σ⁻¹ • u‖ ≤ K)
    (hv : ‖σ⁻¹ • v-w‖ ≤ K) :
    ‖u‖ ≤ K*σ/η ε ∧ ‖v-σ • w‖ ≤ K*σ := by
  rw [mul_div_right_comm]
  refine ⟨denormalize hσ ((le_div_iff₀' (eta_positive he)).mpr hu),denormalize hσ ?_⟩
  rwa [smul_sub,inv_smul_smul₀ hσ.ne']

end FoldExit.Match
