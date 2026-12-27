module

public import Solution.SmoothInput.CompactComparison

@[expose] public section

/-! # Discarding the Galerkin error of the background at each fixed pair order -/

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

def rapidBackground (p : Model) (m : Family) (E : ℝ) (x : Input) :=
  ∀ l : ℕ, ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Ioo 0 E,
    ‖actual 0 m t x-actual n m t x‖ ≤ C/q p n^l

lemma rapidBackground.offset_limit (hl : 0 < p.L) (hb : rapidBackground p m E (flat a,v))
    (H : ℕ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioo 0 E, ‖offset p m a H n v t‖ ≤ δ := by
  obtain ⟨C,hc,hu⟩ := hb (H+1+1)
  have hq : Tendsto (q p) atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_left zero_le_one) (Curvature.frequency_limit hl)
  filter_upwards [hu,eventually_gt_atTop 0,(hq.const_div_atTop C).eventually_le_const hd]
    with n hn hp ht t he
  have hM := mass_pos hl hp one_pos H
  have hf := mass_floor hl hp H 1
  rw [one_pow] at hf
  rw [offset,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hM),inv_mul_le_iff₀ hM]
  apply (hn t he).trans
  refine le_trans ?_ (mul_le_mul hf ht (div_nonneg hc.le (q_pos p n).le) hM.le)
  rw [pow_succ _ (H+1),div_mul_div_comm,one_mul]

lemma centered_comparison (q : Interval h E') (Q : Patch hl B m a δ U)
    (hr : B.δ < W.radius) (hH : p.h < H) (hu : v ∈ U) (hm : avg v = B.b)
    (hf : finiteInput (u,v)) (hb : rapidBackground p m E' (flat a,v)) (hd : 0 < σ) :
    ∀ᶠ n in atTop, close E' (centered hl B m a n (v+wave p H n 1 1))
      (reference hl B m a H n v) σ := by
  have hv := Q.inside _ hu hm
  have ht := (wave_small hl hH zero_le_one 1).const_add v
  rw [add_zero] at ht
  filter_upwards [normalized_pair q Q hH hu hm hf, hb.offset_limit hl H (half_pos hd),
    ht.eventually (uniform_profile hl h hr hv (half_pos hd)),Q.boosted hH,
    eventually_gt_atTop 0] with n he ho hs h₁ hn t ht
  rw [centered,reference,he t ht]
  apply le_trans (dist_sub_sub_le _ _ _ _)
  rw [dist_eq_norm,add_sub_cancel_left]
  exact (add_le_add (ho t ht) (hs (h₁ v hu hm) _ (mul_pos ht.1 (mu_pos hl hn)))).trans_eq
    (add_halves _)

end FoldExit.SmoothInput
