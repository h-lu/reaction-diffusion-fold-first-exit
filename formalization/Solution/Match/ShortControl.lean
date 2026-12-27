module

public import Solution.Match.FastTransient

public section

/-! # Errors stay small on the remaining monotone arc -/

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

lemma short_barrier (P : Margin (μ p 1/2) K A ζ ε σ γ ρ)
    (H : Dynamics p ε (A*σ) K s T U V Z₁) (hl : 0 < p.L)
    (hu : ‖U s‖ ≤ ζ*σ/η ε) (hv : ‖V s‖ ≤ ζ*σ) (hz : |Z₁ s| ≤ ζ*σ)
    (hT : η ε*(T-s) ≤ 2*ρ) (ht : t ∈ Icc s T) :
    ‖V t‖ ≤ γ*σ ∧ |Z₁ t| ≤ γ*σ := by
  let B := envelope (μ p 1/2) K A ζ ε σ s
  have hb (x : ℝ) (hx : x ∈ Icc s T) : 0 < B x ∧ B x ≤ γ*σ :=
    P.bounds hx.1 ((mul_le_mul_of_nonneg_left (sub_le_sub hx.2 le_rfl)
      (eta_positive P.eps).le).trans hT)
  have hc : ContinuousOn B (Icc s t) := fun x _ =>
    (P.derivative s x).continuousAt.continuousWithinAt
  have hi := Icc_subset_Icc (le_refl s) ht.2
  have hh := three_levels ht.1 ((H.slowCont.mono hi).norm.sub hc)
    ((H.timeCont.mono hi).abs.sub hc) (continuousOn_const (c := (-1:ℝ)))
  simp only [Pi.sub_apply,sub_neg,sub_nonpos,neg_lt_zero,neg_nonpos,zero_le_one,zero_lt_one,
    and_true,true_implies] at hh
  have h₀ : ζ*σ < B s := by
    rw [show B s = 2*ζ*σ from envelope_init _ _ _ _ _ _ _]
    linarith only [mul_pos P.small P.mass]
  suffices h : ‖V t‖ < B t ∧ |Z₁ t| < B t from
    ⟨h.1.le.trans (hb t ht).2,h.2.le.trans (hb t ht).2⟩
  refine hh ⟨hv.trans_lt h₀,hz.trans_lt h₀⟩ ?_
  intro x hx hprev h₁ h₂
  have hxt : x ∈ Ioc s T := ⟨hx.1,hx.2.trans ht.2⟩
  have hf (y : ℝ) (hy : y ∈ Icc s x) : ‖V y‖ ≤ σ := by
    have hm : ‖V y‖ ≤ B y := by
      rcases hy.2.eq_or_lt with h|h
      · subst y; exact h₁
      exact (hprev y ⟨hy.1,h⟩).1.le
    exact (hm.trans (hb _ ⟨hy.1,hy.2.trans hxt.2⟩).2).trans
      (mul_le_of_le_one_left P.mass.le P.unit)
  have hr := P.strict (fast_transient P H hl hu (Ioc_subset_Icc_self hxt) hf)
    (hf _ (right_mem_Icc.mpr hx.1.le))
  obtain ⟨v,hv',hvv⟩ := H.slow x hxt
  obtain ⟨w,hw,hww⟩ := H.time x hxt
  have hd := P.derivative s x
  refine ⟨energy_contact hx.1 hv' hd (hb _ (Ioc_subset_Icc_self hxt)).1
    (fun _ hy => (hprev _ hy).1) h₁ hvv hr,?_⟩
  exact scalar_test (a₀:=0) hx.1 hw hd (fun _ hy => (hprev _ hy).2) h₂
    (by simpa using hww) (by simpa using hr)

theorem short_control (P : Margin (μ p 1/2) K A ζ ε σ γ ρ)
    (H : Dynamics p ε (A*σ) K s T U V Z₁) (hl : 0 < p.L)
    (hu : ‖U s‖ ≤ ζ*σ/η ε) (hv : ‖V s‖ ≤ ζ*σ) (hz : |Z₁ s| ≤ ζ*σ)
    (hT : η ε*(T-s) ≤ 2*ρ) (ht : t ∈ Icc s T) :
    ‖U t‖ ≤ ζ*σ/η ε + persistent (μ p 1/2) K A*σ ∧
      ‖V t‖ ≤ γ*σ ∧ |Z₁ t| ≤ γ*σ := by
  have hs {y} (hy : y ∈ Icc s T) := short_barrier P H hl hu hv hz hT hy
  have hh := fast_transient P H hl hu ht (fun x hx =>
    (hs ⟨hx.1,hx.2.trans ht.2⟩).1.trans (mul_le_of_le_one_left P.mass.le P.unit))
  have he := eta_positive P.eps
  have := P.small
  have := P.mass
  exact ⟨hh.trans (add_le_add (mul_le_of_le_one_left (by positivity)
    (decay_le p ht.1)) le_rfl),hs ht⟩

end FoldExit.Match
