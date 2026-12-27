module

public import Solution.Kick.FastSquare

@[expose] public section

/-! # Frequency independent control in a negative norm -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kick
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Trial p (e i) (τ/e i) w}

def weakPair (p : Model) (k : ℕ) (u v : X) (C : ℝ) :=
  ‖lower p k u‖ ≤ C ∧ ‖lower p k v‖ ≤ C

def smallPair (p : Model) (m : Family) (x y : Input) (ε T σ : ℝ) (k : ℕ) (C : ℝ) :=
  ∀ t ∈ Icc 0 T, weakPair p k (Injection.du m x y ε t) (Injection.dv m x y ε t) (C*σ)

lemma slow_difference (D : Trial p ε T w) (hs : 0 < σ)
    (h₁ : ‖lower p k (D.errV m x y σ t)‖ ≤ A) (h₂ : ‖D.η t‖ ≤ C) :
    ‖lower p k (Injection.dv m x y ε t)‖ ≤ (A+C)*σ := by
  have hη := (Correction.lower_antitone p (Nat.zero_le k) (D.η t)).trans
    (by rw [lower_zero]; exact h₂ : ‖lower p 0 (D.η t)‖ ≤ C)
  have hv := (norm_add_le _ _).trans (add_le_add h₁ hη)
  rw [← map_add,Trial.errV,sub_add_cancel,map_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs),← div_eq_inv_mul] at hv
  exact (div_le_iff₀ hs).mp hv

lemma Slice.control (S : Slice J x H τ) (P : Batch h x H α τ ys N e w)
    (D : Accurate m x tr) (hb : ∀ᶠ i in atTop, ∀ t ∈ Icc 0 (τ/e i), ‖(tr i).η t‖ ≤ C) :
    ∃ A > (0:ℝ), ∀ᶠ i in atTop, smallPair p m x (ys i) (e i) (τ/e i)
      (Separation.mass p H (N i) α) (H+5) A := by
  obtain ⟨K,hK⟩ := gain_exists
  let V₀ := major ip + 1 + C
  let U₀ := Deep.gain p S.N₀ (H+5) (dissipation p B.b) * (V₀ + squareCost h K)
  refine ⟨max 1 (max U₀ V₀),one_pos.trans_le (le_max_left _ _),?_⟩
  filter_upwards [P.live,hb,S.uniform_slow P D,P.freq.eventually (eventually_gt_atTop 0)]
    with i hi hb' hv hn
  have hs := mass_pos ip.rp.fc.fb.hL hn P.amp H
  have h₂ := fun t ht => slow_difference (tr i) hs (hv t ht) (hb' t ht)
  intro t ht
  have h₁ := uniform_fast S.model hi S.matrix (by omega) S.cut hK rfl h₂ ht
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hs.le),
    (h₂ t ht).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hs.le)⟩

end FoldExit.Kick
