module

public import Solution.Phase.TerminalFields

@[expose] public section

/-! # Uniform history and increment bounds before a fixed slow time -/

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

abbrev regularBand (h : τ < S) (e : ℕ → ℝ) := band h e (fun i => S/e i)
abbrev regA (m : Family) (x : Input) (e g ξ : ℕ → ℝ) (qs : ℕ → Run) (i : ℕ) :=
  scalar (reference m x e i) (qs i) (ξ i) (g i)

abbrev regV (m : Family) (x : Input) (e g ξ : ℕ → ℝ) (qs : ℕ → Run) (S : ℝ) (i : ℕ) :=
  normV m x e g ξ qs i (S/e i)
abbrev regU (m : Family) (x : Input) (e g ξ : ℕ → ℝ) (qs : ℕ → Run) (S : ℝ) (i : ℕ) :=
  normU m x e g ξ qs i (S/e i)

lemma regular_history (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop,
      Sustained p (reference m x e i) (qs i) (ξ i) (τ/e i) (S/e i) (C*g i) := by
  have ht := Real.sqrt_pos.mpr (sub_pos.mpr hS.2)
  have := d.cost_pos
  have := B₀.widthX_pos
  have := P.cost
  refine ⟨B₀.widthX*(d.cost*A/Real.sqrt ((contact p 0 m x).T-S)),by positivity,?_⟩
  filter_upwards [P.path,P.pre (Ioo_subset_Ico_self hS)] with i hi ht
  have hx := (hi.before ht).1
  rw [root,mul_div_cancel₀ _ hi.slab.eps.ne'] at hx
  exact hx.mono (by apply le_of_eq; ring)

lemma normalize (hs : 0 < σ) (hu : ‖u‖ ≤ A*σ) : ‖σ⁻¹ • u‖ ≤ A := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),← div_eq_inv_mul,div_le_iff₀ hs]
  exact hu

lemma regular_fields (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ t ∈ Icc (τ/e i) (S/e i),
      |regA m x e g ξ qs i t| ≤ C ∧ ‖normU m x e g ξ qs i t‖ ≤ C ∧
      ‖normV m x e g ξ qs i t‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := regular_history P hS
  refine ⟨C,hC,?_⟩
  filter_upwards [P.fine.pos,hb] with i hi h₁ t ht
  obtain ⟨h₂,h₃⟩ := h₁.2 t ht
  refine ⟨?_,normalize hi h₂,normalize hi h₃⟩
  rw [regA,scalar,abs_mul,abs_of_pos (inv_pos.mpr hi),← div_eq_inv_mul,div_le_iff₀ hi]
  exact (ax_le _ _ _ _).trans h₂

lemma slow_flat (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    Tendsto (fun u : Moment => normV m x e g ξ qs u.1 u.2 - regV m x e g ξ qs S u.1)
      (regularBand hS.1 e) (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := regular_history P hS
  have hN := band_index hS.1 e (fun i => S/e i)
  have ht := ((fixed_time P.fine S).comp hN).sub (band_time hS.1 (fixed_time P.fine S))
  have hz := ht.const_mul (B₀.L*C)
  rw [sub_self,mul_zero] at hz
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz)
  filter_upwards [hN.eventually hb,hN.eventually P.path,hN.eventually P.fine.pos,
    hN.eventually (P.pre (Ioo_subset_Ico_self hS)),band_range hS.1 e (fun i => S/e i)]
    with u h₁ h₂ h₃ h₄ h₅
  have he := h₂.slab.eps
  have hg := (h₂.slab.cut ⟨h₄.1,h₄.2.trans h₂.cut.2⟩).move h₂.outer.small.1 h₁
    (right_mem_Icc.mpr h₄.1) h₅.1 h₅.2
  rw [norm_sub_rev,regV,normV,normV,← smul_sub]
  exact normalize h₃ (hg.trans_eq (by simp only [Function.comp_def]; ring))

end FoldExit.RegularArc
