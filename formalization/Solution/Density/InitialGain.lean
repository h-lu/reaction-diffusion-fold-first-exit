module

public import Solution.Stationary.CenterWitness

@[expose] public section

/-! # Gaining derivatives along the early part of the reduced linearized flow -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Density

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary
variable {G : ℝ → X →L[ℝ] X} {U V f g : ℝ → X}
  {P : Evolution p T K G} {H : Correction.Patch h}


def early (p : Model) (k : ℕ) (τ L : ℝ) (G : ℝ → X →L[ℝ] X) :=
  ∀ t ∈ Icc 0 τ, ∀ j ≤ k, ∀ w : X, ‖lower p j (G t w)‖ ≤ L * ‖lower p j w‖

lemma weak_growth (hu : Solves p T G w U) (hG : Generator T K G) (hτ : τ < T)
    (hL : 0 ≤ L) (hg : early p k τ L G) (ht : t ∈ Icc 0 τ) :
    ‖lower p k (U t)‖ ≤ growth L * ‖lower p k w‖ := by
  have ht' := ht.2.trans_lt hτ
  have hm := lower_mild zero_le_one (mild_mono hu (initial_segment ⟨ht.1,ht'⟩)) k
  have hb : ∀ r ∈ Icc 0 t, ∃ y, ‖y‖ ≤ L * (Real.sqrt (T-r))⁻¹ * ‖lower p k (U r)‖ ∧
      spatial p 0 (lower p k (G r (U r)) - y) ≤ 0 := by
    intro r hr
    have hp := sub_pos.mpr (hr.2.trans_lt ht')
    have h₁ : Real.sqrt (T-r) ≤ 1 :=
      Real.sqrt_le_one.mpr ((sub_le_self _ hr.1).trans hG.time.2)
    have h₂ := one_le_inv₀ (Real.sqrt_pos.mpr hp) |>.mpr h₁
    refine ⟨_,(hg r ⟨hr.1,hr.2.trans ht.2⟩ k le_rfl (U r)).trans ?_,by simp [spatial,coef]⟩
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hL h₂) (norm_nonneg _)
  simpa only [growth,mul_zero,add_zero] using
    heat_gronwall ht.1 ht' (by rw [sub_zero]; exact hG.time.2) hL le_rfl hm hb

lemma successive_gain (p : Model) (k : ℕ) (hL : 0 ≤ L) {r : ℕ} (hr : r ≤ k)
    (ha : a ∈ Ioc (0:ℝ) 1) :
    ∃ M > (0:ℝ), ∀ {G : ℝ → X →L[ℝ] X} {T K τ : ℝ} {U : ℝ → X} {w : X},
      Solves p T G w U → Generator T K G → τ ∈ Ioo 0 T → early p k τ L G →
      ∀ t ∈ Icc a τ, ‖lower p (k-r) (U t)‖ ≤ M * ‖lower p k w‖ := by
  induction r generalizing a with
  | zero =>
    refine ⟨growth L,growth_pos _,?_⟩
    intro G T K τ U w hu hG hτ hg t ht
    exact weak_growth hu hG hτ.2 hL hg ⟨ha.1.le.trans ht.1,ht.2⟩
  | succ r ih =>
    have ha' : a/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos ha.1,(half_lt_self ha.1).le.trans ha.2⟩
    obtain ⟨M,hM,hm⟩ := ih (by omega) ha'
    obtain ⟨C,hC⟩ := gain_exists
    have hc := hC.1
    have hd := zero_lt_one.trans_le (factor_ge ha'.1)
    refine ⟨C*(diffusionFactor (a/2)*M + 3*(L*M)),by positivity,?_⟩
    intro G T K τ U w hu hG hτ hg t ht
    have hs := initial_segment (show τ ∈ Ico 0 T from ⟨hτ.1.le,hτ.2⟩)
    have he : k-(r+1)+1 = k-r := by omega
    refine (Recovery.interior_lower (j:=k-(r+1)) (A:=M*‖lower p k w‖)
      (M:=L*(M*‖lower p k w‖)) hC one_pos le_rfl ha'.1.le ht.2 ha'
      (by linarith only [ht.1]) (by positivity) (mild_mono hu hs)
      ((hG.cont.mono hs).clm_apply (hu.2.1.mono hs)) ?_).trans_eq (by ring)
    intro s hs'
    rw [he,one_mul]
    have h₁ := hm hu hG hτ hg s hs'
    exact ⟨h₁,(hg s ⟨ha'.1.le.trans hs'.1,hs'.2⟩ _ (Nat.sub_le k r) _).trans
      (mul_le_mul_of_nonneg_left h₁ hL)⟩

end FoldExit.Density
