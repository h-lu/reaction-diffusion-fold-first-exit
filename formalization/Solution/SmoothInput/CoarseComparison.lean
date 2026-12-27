module

public import Solution.SmoothInput.TerminalDrift

@[expose] public section

/-! # Exit continuity at all parameters bounded away from zero -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothInput
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
variable {U : Set X} {F : ℕ → X → ℝ → Exit}
variable {A : Airy} {D : ℕ → Input → Exit} {Y : ℝ} {r₁ r₂ : Run}

lemma field_endpoints {f g : ℝ → X} {t' : ℝ} (ht : t' = min s t)
    (hf : ‖f s - f t'‖ ≤ Y*(s-t')) (hg : ‖g t - g t'‖ ≤ Y*(t-t'))
    (hfg : ‖f t' - g t'‖ ≤ C) : ‖f s - g t‖ ≤ C + Y*|s-t| := by
  have he : s-t'+(t-t') = |s-t| := by
    rcases le_total s t with h|h
    · rw [ht,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    rw [ht,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [← he,mul_add]
  rw [norm_sub_rev] at hg
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f t') _).trans
    ((add_le_add hf ((norm_sub_le_norm_sub_add_norm_sub _ (g t') _).trans
      (add_le_add hfg hg))).trans_eq (by ring))

lemma exit_gap (hu : drift r₁ s Y) (hv : drift r₂ s Y)
    (hg : Accuracy.distance r₁ r₂ (min r₁.t r₂.t) ≤ C)
    (he : ε ∈ Ioc (0:ℝ) 1) (hy : 0 < Y) :
    dist (r₁.exit ε) (r₂.exit ε) ≤ C+(1+Y)*|r₁.t-r₂.t| := by
  have ht := le_min hu.1 hv.1
  obtain ⟨hu₁,hu₂⟩ := hu.2 _ ⟨ht,min_le_left _ _⟩
  obtain ⟨hv₁,hv₂⟩ := hv.2 _ ⟨ht,min_le_right _ _⟩
  have h₁ := field_endpoints rfl hu₁ hv₁ ((le_max_left _ _).trans hg)
  have h₂ := field_endpoints rfl hu₂ hv₂ ((le_max_right _ _).trans hg)
  have hc : 0 ≤ C := (norm_nonneg _).trans ((le_max_left _ _).trans hg)
  rw [dist_eq_norm,Run.exit,Run.exit,Prod.mk_sub_mk,Prod.mk_sub_mk,
    Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos he.1]
  apply max_le
  · exact (mul_le_mul_of_nonneg_right (he.2.trans (le_add_of_nonneg_right hy.le))
      (abs_nonneg _)).trans (le_add_of_nonneg_left hc)
  exact (max_le h₂ h₁).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)))

def control (_h : Setup ip B m E b θ I) (ε Y : ℝ) :=
  riseWindow p B m ε ∧ ∀ n, ∀ x ∈ ball p B, let r := m.run n ε x
    avg (r.u r.t) = B.ρ ∧ drift r (θ/ε) Y

lemma coarse_gap (J : Upper.Context h) (he : ε ∈ Ioo 0 E) (hy : 0 < Y)
    (hd : control h ε Y) (hx : x ∈ ball p B) (hx' : y ∈ ball p B)
    (hg : Accuracy.amplification ip B.b ε * ‖x-y‖ ≤ C) (hc : C < rise B.ρ) (n : ℕ) :
    dist (actual n m ε x) (actual n m ε y) ≤ C+(1+Y)*(C/rise B.ρ) := by
  have h₁ := h.H.entry n x hx ε he
  have h₂ := h.H.entry n y hx' ε he
  have hu := hd.2 n _ hx
  have hv := hd.2 n _ hx'
  have hp := rise_pos h.H.hρ
  have ht := (Accuracy.common_time h.hh h₁ h₂ (hd.1 n _ hx) (hd.1 n _ hx') hu.1 hv.1).trans hg
  rw [← le_div_iff₀' hp] at ht
  have hl := (min_le_iff.mp ht).resolve_left (not_le.mpr ((div_lt_one hp).mpr hc))
  exact (exit_gap hu.2 hv.2 ((Accuracy.common_gap h.hh h₁ h₂
    (right_mem_Icc.mpr (le_min h₁.stopped.pos.le h₂.stopped.pos.le))).trans hg)
    ⟨he.1,(he.2.trans J.unit).le⟩ hy).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by positivity)))

end FoldExit.SmoothInput
