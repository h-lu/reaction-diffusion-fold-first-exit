module

public import Solution.Phase.EdgeScalar

@[expose] public section

/-! # Vanishing of the corrected mean in the scale σ/η at the pre-pole time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Phase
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

abbrev EndV (ip : IncomingParams p) (m : Family) (x : Input) (e g ξ : ℕ → ℝ)
    (qs : ℕ → Run) (ρ : ℝ) (i : ℕ) := normV m x e g ξ qs i (last ip m x e ρ i)

abbrev EndA (ip : IncomingParams p) (m : Family) (x : Input) (e g ξ : ℕ → ℝ)
    (qs : ℕ → Run) (ρ : ℝ) (i : ℕ) :=
  scalar (reference m x e i) (qs i) (ξ i) (g i) (last ip m x e ρ i)

lemma pre_small (P : Travel d x τ ρ A M K e g ξ qs)
    (ht : t ∈ Ioo τ (contact p 0 m x).T) (hc : 0 < C) :
    ∀ᶠ i in atTop,
      η (e i)*|scalar (reference m x e i) (qs i) (ξ i) (g i) (t/e i)| < C := by
  let D := B₀.widthX*(d.cost*A/Real.sqrt ((contact p 0 m x).T-t))
  have hd : Tendsto (fun i => η (e i)*D) atTop (𝓝 0) := by
    simpa using (eta_at_zero.comp P.fine.eps).mul_const D
  filter_upwards [P.path,P.pre (Ioo_subset_Ico_self ht),P.fine.pos,
    hd.eventually (gt_mem_nhds hc)] with i hi hu hp h₁
  have hb := scalar_small hi hp hu
  rw [root,mul_div_cancel₀ _ hi.slab.eps.ne'] at hb
  exact (mul_le_mul_of_nonneg_left hb (eta_positive hi.slab.eps).le).trans_lt h₁

theorem terminal_mean (P : Travel d x τ ρ A M K e g ξ qs) (J : Upper.Context h)
    (hv : Av p 0 (chart ip) (contact p 0 m x) v = 0)
    (hV : FinalControl (contact p 0 m x).T τ e (last ip m x e ρ) (normV m x e g ξ qs) v) :
    Tendsto (fun i => η (e i)*|EndA ip m x e g ξ qs ρ i|) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun u hu => P.fine.positive.mono fun _ he => hu.trans_le
    (mul_nonneg (eta_positive he).le (abs_nonneg _)),?_⟩
  intro y hy
  let C := y/Real.exp ((K+1)*K)
  have hc : 0 < C := div_pos hy (Real.exp_pos _)
  have hd := lt_min (mul_pos (Transport.damping_pos h.H.hb.1) hc) hc
  obtain ⟨t,ht,hb⟩ := (eventually_band P.time.2 P.fine.positive).mp
    ((terminal_forcing P J hv hV).abs.eventually (gt_mem_nhds (by rwa [abs_zero] :
      |(0:ℝ)| < min (dampingRate B.b*C) C)))
  filter_upwards [hb,pre_small P ht hc,P.path,P.pre (Ioo_subset_Ico_self ht),P.fine.pos]
    with i hi h₁ h₂ h₃ h₄
  have hm := damp_cut h₂ h₄ h₃ hc h₁ (fun _ h => (lt_min_iff.mp (hi _ h)).1)
  have hz := inner_scalar h₂ h₄ hc hm (fun _ h =>
    (lt_min_iff.mp (hi _ ⟨h₃.2.trans h.1,h.2⟩)).2)
  exact hz.trans_eq (div_mul_cancel₀ y (Real.exp_pos _).ne')

end FoldExit.Phase
