module

public import Solution.SmoothInput.SingularBackground

public section

/-! # Forcing and distance estimates for a truncated trajectory and the PDE -/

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
variable {H₀ : ℕ} {P : ℝ → Exit}
open FoldExit.Tails
variable {Z : Contact} {n₀ : ℕ}
open FoldExit.Accuracy
variable {B₁ : LagBall ip} {S : StripData ip B₁ B.b} {J₁ : LagRates} {q₀ : ℝ} {Z' : Contact}

lemma rank_forcing (hu : Entry S J₁ q₀ n ε x Z r₁)
    (hv : Entry S J₁ q₀ 0 ε x Z' r₂) (he : ε ≤ 1)
    (ht : t ∈ Icc 0 r₁.t) (ht' : t ∈ Icc 0 r₂.t)
    (htail : FourTails p n 0 0 r₂ ε t C) :
    ‖FoldExit.F p n ε (r₁.u t) (r₁.v t) - FoldExit.F p 0 ε (r₂.u t) (r₂.v t)‖ ≤
      lipschitz ip ε * (distance r₁ r₂ t+C) ∧
    ‖ε • FoldExit.G p n ε (r₁.u t) (r₁.v t) - ε • FoldExit.G p 0 ε (r₂.u t) (r₂.v t)‖ ≤
      lipschitz ip ε * (distance r₁ r₂ t+C) := by
  obtain ⟨h₁,h₂⟩ := hu.small_fields _ ht
  obtain ⟨h₃,h₄⟩ := hv.small_fields _ ht'
  have hp := hu.he.1
  have hh : ε ∈ Icc 0 ip.e_safe := ⟨hp.le,hu.he.2.le.trans S.hsafe⟩
  have hd : 0 ≤ distance r₁ r₂ t := le_max_of_le_left (norm_nonneg _)
  have hb : 1 ≤ lipschitz ip ε := ip.hL_F_e_ge.trans (le_max_left _ _)
  have hc : C ≤ lipschitz ip ε * C := le_mul_of_one_le_left htail.fast.nn hb
  rw [mul_add]
  constructor
  · have hg := ip.hF_lip n ε hh _ _ _ _ h₁ h₂ h₃ h₄
    refine (norm_sub_le_norm_sub_add_norm_sub _ (FoldExit.F p n ε (r₂.u t) (r₂.v t)) _).trans
      (add_le_add (hg.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)) ?_)
    have heq : FoldExit.F p n ε (r₂.u t) (r₂.v t) =
        proj n (FoldExit.F p 0 ε (r₂.u t) (r₂.v t)) := by simp only [FoldExit.F,proj_zero]
    rw [norm_sub_rev,heq]
    exact htail.F.norm.trans hc
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ε • FoldExit.G p n ε (r₂.u t) (r₂.v t)) _).trans
    (add_le_add ?_ ?_)
  · rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (ip.hG_lip n ε hh _ _ _ _ h₁ h₂ h₃ h₄) hp.le).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd))
  have heq : FoldExit.G p n ε (r₂.u t) (r₂.v t) =
      proj n (FoldExit.G p 0 ε (r₂.u t) (r₂.v t)) := by
    rw [FoldExit.G,FoldExit.G,proj_zero,← projCLM_eq_proj n (_+_),map_add,projCLM_eq_proj,
      proj_flat,projCLM_eq_proj]
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hp,norm_sub_rev,heq]
  exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (htail.G.norm.trans hc)

lemma initial_gap (hv : Entry S J₁ q₀ 0 ε x Z' r₂)
    (htail : FourTails p n 0 0 r₂ ε 0 C) :
    ‖proj n (down p x.1)-proj 0 (down p x.1)‖ ≤ C ∧
      ‖proj n (down p x.2)-proj 0 (down p x.2)‖ ≤ C := by
  obtain ⟨hf,hg⟩ := hv.stopped.mild le_rfl
  have hu := htail.fast.norm
  have hs := htail.slow.norm
  rw [hf.1,proj_zero] at hu
  rw [hg.1,proj_zero] at hs
  rw [proj_zero,proj_zero,norm_sub_rev,norm_sub_rev (proj n (down p x.2))]
  exact ⟨hu,hs⟩

end FoldExit.SmoothInput
