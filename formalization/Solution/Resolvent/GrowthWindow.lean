module

public import Solution.Resolvent.PoleGronwall

@[expose] public section

/-! # Regularity on every compact subinterval and uniform growth at its right endpoint -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Resolvent
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}

structure Window (p : Model) (n : ℕ) (a t T : ℝ) (U V : ℝ → X) : Prop where
  time : t ∈ Ico a T
  length : T-a ≤ 1
  solution : mild p n 1 a (Icc a t) (U a) V U
  forcing : ContinuousOn V (Icc a t)
  initial : ∀ j, ∃ A, Sob p j (U a) A
  operators : ∀ j, ∃ L > (0:ℝ), ∃ K > (0:ℝ), ∀ x ∈ Icc a t, ∀ M,
    Sob p j (U x) M → Sob p j (V x) (L*(Real.sqrt (T-x))⁻¹*M + K*(T-x)⁻¹)

lemma Window.interior (h : Window p n a t T U V) (j : ℕ) :
    ∃ A, ∀ x ∈ Icc a t, Sob p j (U x) A := by
  induction j with
  | zero =>
    obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn h.solution.2.1
    exact ⟨A,fun x hx => sob_zero.mpr (hA x hx)⟩
  | succ j ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨C,hC⟩ := h.initial (j+1)
    obtain ⟨L,hL,K,hK,hb⟩ := h.operators j
    obtain ⟨D,hD⟩ := gain_exists
    let M := L*(Real.sqrt (T-t))⁻¹*A + K*(T-t)⁻¹
    have ha := (hA t (right_mem_Icc.mpr h.time.1)).nn
    have ht := sub_pos.mpr h.time.2
    have hm : 0 ≤ M := by unfold M; positivity
    refine ⟨C+D*(3*M),?_⟩
    intro y hy
    have he : 1*(y-a) ≤ 1 := by
      rw [one_mul]
      exact (sub_le_sub_right (hy.2.trans h.time.2.le) _).trans h.length
    have hs : Icc a y ⊆ Icc a t := Icc_subset_Icc_right hy.2
    refine hD.from_initial one_pos hy.1 he hm (mild_mono h.solution hs)
      (h.forcing.mono hs) ?_ hC
    intro x hx
    refine (hb x (hs hx) _ (hA x (hs hx))).mono ?_
    rw [one_mul]
    unfold M
    have hh := sub_le_sub_left (hs hx).2 T
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (inv_anti₀ (Real.sqrt_pos.mpr ht) (Real.sqrt_le_sqrt hh)) hL.le) ha)
      (mul_le_mul_of_nonneg_left (inv_anti₀ ht hh) hK.le)

lemma Window.growth (h : Window p n a t T U V) (hL : 0 < p.L)
    (hK : 0 ≤ K) (hl : 0 ≤ L) (hw : Sob p j (U a) C)
    (hb : ∀ x ∈ Icc a t, ∀ M, Sob p j (U x) M →
      Sob p j (V x) (L*(Real.sqrt (T-x))⁻¹*M + K*(T-x)⁻¹)) :
    Sob p j (U t) (Real.exp (2*L)*(C+1+K)*logWeight (T-t)) := by
  obtain ⟨A,hA⟩ := h.interior (j+2)
  refine (sob_growth hL h.time h.length hK hl h.solution hw hA hb).mono ?_
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right
    (add_nonneg hw.nn zero_le_one) (logWeight_one _)) le_rfl) (Real.exp_pos _).le

end FoldExit.Resolvent
