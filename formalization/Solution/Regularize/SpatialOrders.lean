module

public import Solution.Regularize.SpatialStep

public section

/-! # Interior estimates from negative to arbitrary positive orders -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Regularize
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
variable {ys : ℕ → Input} {tr : ∀ i : ℕ, Kick.Trial p (e i) (τ/e i) w}
open FoldExit.Kick FoldExit.Recovery
variable {R₀ : ℝ} {ψ : Reaction}
variable {o o' : Order}

lemma descending (h : Setup ip B m E b θ I) (j k : ℕ) : Estimate h (j+k) (.weak j) := by
  induction k generalizing j with
  | zero =>
    intro a ha
    exact ⟨1,one_pos,fun _ _ hb ht _ => hb _ ht⟩
  | succ k ih =>
    rw [show j+k.succ = j+1+k by omega]
    exact improve (.weak j) (ih (j+1))

lemma ascending (h : Setup ip B m E b θ I) (k j : ℕ) : Estimate h k (.strong j) := by
  induction j with
  | zero =>
    have hi := descending h 0 k
    rw [zero_add] at hi
    intro a ha
    obtain ⟨M,hm,hM⟩ := hi a ha
    refine ⟨M,hm,?_⟩
    intro x y ε T σ t P hσ hb ht hat
    have h₁ := hM P hσ hb ht hat
    exact ⟨(Order.zero p _ _).mp h₁.1,(Order.zero p _ _).mp h₁.2⟩
  | succ j ih => exact improve (.strong j) ih

lemma smoothing (h : Setup ip B m E b θ I) (ha : 0 < a) (k j : ℕ) :
    ∃ M > (0:ℝ), ∀ {x y ε T σ C t}, Motion h x y ε T → 0 ≤ σ → 0 ≤ C →
      smallPair p m x y ε T σ k C → t ∈ Icc 0 T → a ≤ ε*t →
      Fields p j (σ⁻¹ • Injection.du m x y ε t) (σ⁻¹ • Injection.dv m x y ε t) (M*C) := by
  obtain ⟨M,hm,hM⟩ := ascending h k j (min a 1) ⟨lt_min ha one_pos,min_le_right _ _⟩
  refine ⟨M,hm,?_⟩
  intro x y ε T σ C t P hσ hc hb ht hat
  have hb' : smallPair p m x y ε T (C*σ) k 1 := by simpa only [smallPair,one_mul] using hb
  have he := hM P (mul_nonneg hc hσ) hb' ht ((min_le_left _ _).trans hat)
  have hh {w : X} (hw : Sob p j w (M*(C*σ))) : Sob p j (σ⁻¹ • w) (M*C) := by
    refine (sob_smul hw _).mono ?_
    rw [abs_of_nonneg (inv_nonneg.mpr hσ),← mul_assoc M,← div_eq_inv_mul]
    rcases hσ.eq_or_lt with h₀ | h₀
    · rw [← h₀,div_zero]
      positivity
    exact (div_le_iff₀ h₀).mpr le_rfl
  exact ⟨hh he.1,hh he.2⟩

theorem slice_smoothing (S : Slice J x H τ) (P : Batch h x H α τ ys N e w)
    (D : Accurate m x tr) (hb : ∀ᶠ i in atTop, ∀ t ∈ Icc 0 (τ/e i), ‖(tr i).η t‖ ≤ C)
    (ha : 0 < a) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ᶠ i in atTop, ∀ t ∈ Icc 0 (τ/e i), a ≤ e i*t →
      Fields p j ((Separation.mass p H (N i) α)⁻¹ • Injection.du m x (ys i) (e i) t)
        ((Separation.mass p H (N i) α)⁻¹ • Injection.dv m x (ys i) (e i) t) A := by
  obtain ⟨A,hA,hb'⟩ := S.control P D hb
  obtain ⟨M,hm,hM⟩ := smoothing h ha (H+5) j
  refine ⟨M*A,mul_pos hm hA,?_⟩
  filter_upwards [P.live,hb',P.freq.eventually (eventually_gt_atTop 0)] with i hi hi' hn
  exact fun _ ht hat => hM hi.toMotion (mass_pos ip.rp.fc.fb.hL hn P.amp H).le hA.le hi' ht hat

end FoldExit.Regularize
