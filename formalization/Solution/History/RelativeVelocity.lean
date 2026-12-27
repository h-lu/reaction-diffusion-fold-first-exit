module

public import Solution.Quadrature.TerminalRegularity

@[expose] public section

/-! # Relative velocity and one-sided comparison of inverse clocks -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.History
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
open FoldExit.FiniteValue
variable {d₀ : RangeData h}
variable {z : Contact} {ι : Type} {D' : Type} [NormedAddCommGroup D']
  {U₁ U₂ : Test d₀ → X}
variable {s₀ : ι → ℝ} {V₁ V₂ Y₁ Y₂ : ι → X} {c₁ c₂ : ι → ℝ} {rank : ι → ℕ}
open FoldExit.ExitData FoldExit.AiryPole
open FoldExit.PoleData
variable {D₁ D₂ : ℝ → ℝ}
variable {J : Quadrature.Bounds d₀}
variable {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  {f₁ f₂ : ℝ → W₀}
open FoldExit.Quadrature
variable {o : ℝ → ℝ} {Z₀ : ℝ → ℝ → X} {z₀ : Test d₀}

abbrev clockMap (z : Test d₀) (k : ℕ) :=
  timeMap (speedAt z k) (curvature z k) (cubicAt z k)

lemma clock_rate (J : Bounds d₀) (ht : t ∈ Ioc 0 (width z₀ k)) :
    HasDerivAt (clockMap z₀ k) (speedAt z₀ k t)⁻¹ t :=
  timeMap_deriv (J.density z₀ k).time (J.density z₀ k).kpos ht

lemma clock_mono (J : Bounds d₀) (z : Test d₀) (k : ℕ) :
    MonotoneOn (clockMap z k) (Ioc 0 (width z k)) := by
  intro a ha b hb hab
  have hs : Icc a b ⊆ Ioc 0 (width z k) := fun _ hy => ⟨ha.1.trans_le hy.1,hy.2.trans hb.2⟩
  have he := scalar_majorant (c:=fun _ => (0:ℝ)) (h:=clockMap z k) hab continuousOn_const
    (fun y hy => (clock_rate J (hs hy)).continuousAt.continuousWithinAt) (by
      intro y hy
      have ht := hs (Ioo_subset_Icc_self hy)
      exact ⟨_,_,hasDerivAt_const _ _,clock_rate J ht,(inv_pos.mpr ((J.density z k).pos ht)).le⟩)
  exact sub_nonneg.mp ((sub_self _).symm.trans_le he)

def Relative (z : Test d₀) (k l : ℕ) (C : ℝ) :=
  ∀ x ∈ Ioc 0 (common z), (speedAt z l x)⁻¹ ≤ (1+C*z.rate)*(speedAt z k x)⁻¹

lemma relative_single (J : Bounds d₀) (u : Step d₀) (hk : u.z.active k) (hl : u.z.active l)
    (hc : 0 < C) (he : |Quadrature.leading u k-Quadrature.leading u l| ≤ C*u.error) :
    (speedAt u.z l u.x)⁻¹ ≤ (1+8*C*u.z.rate)*(speedAt u.z k u.x)⁻¹ := by
  have hv := (J.density u.z k).pos (u.region hk)
  have hu := (J.density u.z l).pos (u.region hl)
  have hr : 0 ≤ u.z.rate := (test_inputs d₀).close.nn u.z
  have h₁ := (abs_le.mp he).2.trans (mul_le_mul_of_nonneg_left (fine_le p u.z.n) hc.le)
  have h₂ := mul_le_mul_of_nonneg_left (leading_lower J u hl) (mul_nonneg hc.le hr)
  have h₃ : Quadrature.leading u k ≤ (1+8*C*u.z.rate)*Quadrature.leading u l := by
    change Quadrature.leading u k-Quadrature.leading u l ≤ C*u.z.rate at h₁
    linarith only [h₁,h₂]
  rw [Quadrature.leading,Quadrature.leading,← mul_div_assoc] at h₃
  rw [← div_eq_mul_inv,le_div_iff₀ hv,inv_mul_le_iff₀ hu,mul_comm]
  exact (div_le_div_iff_of_pos_right (sq_pos_of_pos u.pos)).mp h₃

lemma relative_both (J : Bounds d₀) :
    ∃ C > (0:ℝ), ∀ z : Test d₀, Relative z z.n 0 C ∧ Relative z 0 z.n C := by
  obtain ⟨C,hC,hc⟩ := (leading_pair J).bounds
  refine ⟨8*C,by positivity,fun z => ⟨?_,?_⟩⟩
  · intro x hx
    let u : Step d₀ := ⟨⟨z,x,Ioc_subset_Icc_self hx⟩,hx.1⟩
    exact relative_single J u (Or.inl rfl) (Or.inr rfl) hC (hc u).2.2
  intro x hx
  let u : Step d₀ := ⟨⟨z,x,Ioc_subset_Icc_self hx⟩,hx.1⟩
  apply relative_single J u (Or.inr rfl) (Or.inl rfl) hC
  rw [abs_sub_comm]
  exact (hc u).2.2

end FoldExit.History
