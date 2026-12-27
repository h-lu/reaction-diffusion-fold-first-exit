module

public import Solution.Shift.StripSmoothing

@[expose] public section

/-! # Common launch data from an early response -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Shift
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

abbrev perturbed (m : Family) (ys : ℕ → Input) (e : ℕ → ℝ) (i : ℕ) :=
  m.run 0 (e i) (ys i)

def startData (p : Model) (m : Family) (x : Input) (ys : ℕ → Input) (τ : ℝ)
    (e g ξ : ℕ → ℝ) (A : ℝ) :=
  ∀ᶠ i in atTop,
    Fields p 2 (ux (reference m x e i) (perturbed m ys e i) (ξ i) (τ/e i))
      (vx (reference m x e i) (perturbed m ys e i) (ξ i) (τ/e i)) (A*g i)

structure Seed (h : Setup ip B m E b θ I) (x : Input) (ys : ℕ → Input) (τ : ℝ)
    (e g : ℕ → ℝ) (v : X) : Prop where
  fine : Fine e g
  base : x ∈ ball p B
  time : 0 < τ
  short : 2*τ ≤ θ
  live : ∀ᶠ i in atTop, ys i ∈ ball p B ∧ e i ∈ Ioo 0 E ∧
    2*τ/e i ≤ (reference m x e i).t ∧ 2*τ/e i ≤ (perturbed m ys e i).t
  fields : ∃ A > (0:ℝ), startData p m x ys τ e g 0 A
  response : Tendsto (regV m x e g 0 (perturbed m ys e) τ) atTop (𝓝 v)

lemma Seed.before (P : Seed h x ys τ e g v) :
    τ ∈ Ioo 0 (contact p 0 m x).T :=
  ⟨P.time,(by linarith only [P.time,P.short] : τ < θ).trans
    ((h.first P.base 0).trans_le (min_le_left _ _))⟩

lemma Seed.level (P : Seed h x ys τ e g v) : τ/8 ∈ Ioc (0:ℝ) 1 :=
  ⟨by have := P.time; positivity,by linarith only [P.time,P.short,h.width.one]⟩

lemma unscale {j : ℕ} (hσ : 0 < σ) (hu : Sob p j (σ⁻¹ • u) C) :
    Sob p j u (C*σ) := by
  have hh := sob_smul hu σ
  rwa [smul_inv_smul₀ hσ.ne',abs_of_pos hσ,mul_comm σ C] at hh

variable {H₁ : ℕ} {N₁ : ℕ → ℕ} {α₁ : ℝ}

abbrev massSeq (p : Model) (H₁ : ℕ) (N₁ : ℕ → ℕ) (α₁ : ℝ) (i : ℕ) :=
  Separation.mass p H₁ (N₁ i) α₁

lemma of_response (hτ : τ ∈ Ioc 0 θ)
    (hm : ∀ᶠ i in atTop, Injection.Motion h x (ys i) (e i) (τ/e i))
    (hf : Fine e (massSeq p H₁ N₁ α₁))
    (hP : Relaxation.InitialResponse p m x ys H₁ N₁ α₁ e τ V) :
    Seed h x ys (τ/2) e (massSeq p H₁ N₁ α₁) (V (τ/2)) := by
  have ht := half_pos hτ.1
  have hs : τ/2 ∈ Ioc 0 τ := ⟨ht,(half_lt_self hτ.1).le⟩
  refine ⟨hf,(hm.exists.choose_spec).base,ht,by rw [mul_div_cancel₀ _ two_ne_zero]; exact hτ.2,?_,?_,?_⟩
  · filter_upwards [hm] with i hi
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact ⟨hi.perturbed,hi.param,hi.live⟩
  · obtain ⟨C,hC,hb⟩ := hP.regularity _ ht 2
    refine ⟨C,hC,?_⟩
    filter_upwards [hf.positive,hf.pos,hb] with i he hg hi
    have hu := hi _ ⟨div_nonneg ht.le he.le,div_le_div_of_nonneg_right hs.2 he.le⟩
      (mul_div_cancel₀ (τ/2) he.ne').ge
    simp only [Regularize.deltaU,Regularize.deltaV,Injection.du,Injection.dv,errU,errV,proj_zero] at hu
    simp only [ux,vx,Pi.zero_apply,add_zero]
    exact ⟨unscale hg hu.fast,unscale hg hu.slow⟩
  refine (hP.convergence _ hs).congr' (Eventually.of_forall fun i => ?_)
  simp only [Regularize.deltaV,Injection.dv,errV,proj_zero,regV,normV,vx,Pi.zero_apply,add_zero,
    reference,perturbed,massSeq]

end FoldExit.Shift
