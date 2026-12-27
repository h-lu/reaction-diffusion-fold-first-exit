module

public import Solution.Transport.OuterSlope

public section

/-! # Left derivatives at the first contact with a strict comparison function -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Transport
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Paths h l e σ}

lemma scalar_test {f a : ℝ → ℝ} {d d' a₀ : ℝ}
    (ht : s < t) (hf : HasDerivWithinAt f d (Iic t) t) (ha : HasDerivAt a d' t)
    (hprev : ∀ y ∈ Ico s t, |f y| < a y) (he : |f t| ≤ a t)
    (hd : |d-a₀*f t| ≤ M) (hb : a₀*a t+M < d') : |f t| < a t := by
  refine he.lt_of_ne fun heq => ?_
  rcases le_total 0 (f t) with h|h
  · rw [abs_of_nonneg h] at heq
    have hx := left_contact (L := 0) hf ha.hasDerivWithinAt heq (by
      filter_upwards [Ioo_mem_nhdsLT ht] with y hy
      simpa using (le_abs_self (f y)).trans (hprev y ⟨hy.1.le,hy.2⟩).le)
    rw [heq] at hd
    linarith only [hx,hb,(abs_le.mp hd).2]
  rw [abs_of_nonpos h] at heq
  have hx := left_contact (L := 0) hf.neg ha.hasDerivWithinAt heq (by
    filter_upwards [Ioo_mem_nhdsLT ht] with y hy
    simpa using (neg_le_abs (f y)).trans (hprev y ⟨hy.1.le,hy.2⟩).le)
  rw [← heq] at hb
  linarith only [hx,hb,(abs_le.mp hd).1]

lemma vector_test {f : ℝ → X} {a : ℝ → ℝ} {d : X} {d' : ℝ}
    (ht : s < t) (hf : HasDerivWithinAt f d (Iic t) t) (ha : HasDerivAt a d' t)
    (hp : 0 < a t) (hprev : ∀ y ∈ Ico s t, ‖f y‖ < a y) (he : ‖f t‖ ≤ a t)
    (hb : ‖d‖ < d') : ‖f t‖ < a t := by
  refine he.lt_of_ne fun heq => ?_
  have hp' := hp.trans_eq heq.symm
  have hx := left_contact (L := 0) (norm_left_derivative hf hp') ha.hasDerivWithinAt heq (by
    filter_upwards [Ioo_mem_nhdsLT ht] with y hy
    simpa using (hprev y ⟨hy.1.le,hy.2⟩).le)
  rw [sub_zero] at hx
  exact hb.not_ge (hx.trans ((div_le_iff₀ hp').mpr
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _))))

lemma three_levels {u v w : ℝ → ℝ} (hst : s ≤ t) (hu : ContinuousOn u (Icc s t))
    (hv : ContinuousOn v (Icc s t)) (hw : ContinuousOn w (Icc s t))
    (hs : u s < 0 ∧ v s < 0 ∧ w s < 0)
    (hc : ∀ x ∈ Ioc s t, (∀ y ∈ Ico s x, u y < 0 ∧ v y < 0 ∧ w y < 0) →
      u x ≤ 0 → v x ≤ 0 → w x ≤ 0 → u x < 0 ∧ v x < 0 ∧ w x < 0) :
    u t < 0 ∧ v t < 0 ∧ w t < 0 := by
  have he (x : ℝ) : max (u x) (max (v x) (w x)) < 0 ↔
      u x < 0 ∧ v x < 0 ∧ w x < 0 := by simp
  rw [← he]
  by_contra! h
  obtain ⟨x,hx,h₁,h₂⟩ := first_level hst (hu.sup (hv.sup hw)) ((he s).mpr hs) h
  obtain ⟨ha,hb,hc'⟩ := (show u x ≤ 0 ∧ v x ≤ 0 ∧ w x ≤ 0 by
    simpa using h₁.le)
  exact h₁.not_lt ((he x).mpr (hc x hx (fun y hy => (he y).mp (h₂ y hy)) ha hb hc'))

end FoldExit.Transport
