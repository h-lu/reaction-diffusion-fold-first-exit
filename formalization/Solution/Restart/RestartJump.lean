module

public import Solution.Restart.RestartStability

@[expose] public section

/-! # Terminal bounds from the reduced jump on a regular section -/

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

lemma end_ordered (hu : Member W u) (hv : Member W v)
    (hs : s ∈ Ico 0 (common m u v)) (he : (orbit m u).T ≤ (orbit m v).T) :
    ‖(orbit m u).v-(orbit m v).v‖ ≤ terminalCost ip W.M*‖(orbit m u).path s-(orbit m v).path s‖ := by
  have hd := resume_bound hu hv hs (t:=(orbit m u).T) ⟨hs.2.le.trans (min_le_left _ _),le_min le_rfl he⟩
  have ht : (orbit m u).T ∈ Icc (B.b/4) (orbit m v).T :=
    ⟨by linarith only [W.level.1,hu.window.lo],he⟩
  have hg := ((W.path.near hv.window).2 _ ht).1.trans
    (mul_le_mul_of_nonneg_left (resume_ordered hu hv hs he) W.path.pos.le)
  rw [terminalCost,add_comm,add_mul,mul_assoc W.M]
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((orbit m v).path (orbit m u).T) _).trans
    (add_le_add hd hg)

lemma resume_end (hu : Member W u) (hv : Member W v)
    (hs : s ∈ Ico 0 (common m u v)) :
    ‖(orbit m u).v-(orbit m v).v‖ ≤ terminalCost ip W.M*‖(orbit m u).path s-(orbit m v).path s‖ := by
  rcases le_total (orbit m u).T (orbit m v).T with ht|ht
  · exact end_ordered hu hv hs ht
  rw [norm_sub_rev,norm_sub_rev ((orbit m u).path s)]
  exact end_ordered hv hu (by rwa [common_eq]) ht


def difference (p : Model) (m : Family) (x : Input) (ys : ℕ → Input) (τ : ℝ) (i : ℕ) :=
  RegularArc.sample p m (ys i) τ - RegularArc.sample p m x τ

lemma sample_error (hx : x ∈ ball p B) (he : ε ∈ Ioo 0 E) (ht : τ ∈ Icc 0 (B.b/2))
    (hl : τ/ε ≤ (m.run 0 ε x).t) (h : Setup ip B m E b θ I) :
    ‖(m.run 0 ε x).v (τ/ε)-RegularArc.sample p m x τ‖ ≤ h.S.V*ε := by
  have hh := ((h.H.entry 0 x hx _ he).strip ⟨div_nonneg ht.1 he.1.le,hl⟩
    (by rw [mul_div_cancel₀ _ he.1.ne']; exact ht.2)).2.2.2
  rwa [mul_div_cancel₀ _ he.1.ne'] at hh

lemma seed_jump (P : Seed h x ys τ e g v) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ‖difference p m x ys τ i‖ ≤ C*g i+2*h.S.V*e i := by
  obtain ⟨C,hC,hb⟩ := P.fields
  refine ⟨C,hC,?_⟩
  have ht : τ ≤ 2*τ := by linarith only [P.time]
  have hs : τ ∈ Icc 0 (B.b/2) := ⟨P.time.le,ht.trans (P.short.trans h.time.2)⟩
  filter_upwards [P.live,hb] with i hi hj
  have he := hi.2.1
  have hh := div_le_div_of_nonneg_right ht he.1.le
  have h₁ := sample_error P.base he hs (hh.trans hi.2.2.1) h
  have h₂ := sample_error hi.1 he hs (hh.trans hi.2.2.2) h
  rw [norm_sub_rev] at h₂
  have h₃ := hj.slow.norm
  simp only [vx,Pi.zero_apply,add_zero,reference,Shift.perturbed] at h₃
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((m.run 0 (e i) (ys i)).v (τ/e i)) _).trans
    ((add_le_add h₂ ((norm_sub_le_norm_sub_add_norm_sub _ ((m.run 0 (e i) x).v (τ/e i)) _).trans
      (add_le_add h₃ h₁))).trans_eq (by ring))

end FoldExit.Restart
