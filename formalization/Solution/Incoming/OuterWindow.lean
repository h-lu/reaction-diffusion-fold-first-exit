module

public import Solution.Incoming.SlowTaylor

@[expose] public section

/-! # A time modulus for the moving corrector -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box}
    {S : StripData ip D B.b} {J : LagRates} {q₀ e s t k N : ℝ}
    {n : ℕ} {x : Input} {z : Contact} {r : Run} {A : OperatorWindow ip}

structure OuterWindow (A : OperatorWindow ip) (n : ℕ) (r : Run) (e s t k N : ℝ) : Prop where
  start : 2 ≤ s
  order : s ≤ t
  stop : t ≤ r.t
  eps : e < A.E
  radius : e < ip.R_inc
  domain : ∀ y ∈ Icc s t, RootRegion ip n k (r.v y)
  size : ∀ y ∈ Icc s t, max e ‖r.u y-(buildChart ip.rp.fc n).lower (r.v y)‖ ≤ N

lemma OuterWindow.inRun (w : OuterWindow A n r e s t k N) {y : ℝ} (hy : y ∈ Icc s t) :
    y ∈ Ioc 0 r.t := ⟨(by norm_num : (0:ℝ)<2).trans_le (w.start.trans hy.1),hy.2.trans w.stop⟩

def motionCost (A : OperatorWindow ip) (k e s : ℝ) :=
  e * (A.Rlip * k^4 * (e * (A.V * (1 + (e*s)⁻¹))))

lemma motionCost_nonneg (A : OperatorWindow ip) (k : ℝ) (he : 0 < e) (hs : 2 ≤ s) :
    0 ≤ motionCost A k e s := by
  have := A.Rlip_nonneg
  have := A.hV
  have : 0 < s := (by norm_num : (0:ℝ)<2).trans_le hs
  unfold motionCost
  positivity

lemma OuterWindow.lap (w : OuterWindow A n r e s t k N)
    (h : Entry S J q₀ n e x z r) {a : ℝ} (ha : a ∈ Icc s t) :
    ∃ d, FoldExit.lap p (r.v a) d := by
  obtain ⟨_,_,_,hl,_⟩ := h.slow_velocity A w.eps (w.inRun ha) (w.start.trans ha.1)
  exact ⟨_,hl⟩

lemma OuterWindow.motion (w : OuterWindow A n r e s t k N)
    (h : Entry S J q₀ n e x z r) {a b : ℝ} (ha : a ∈ Icc s t)
    (hb : b ∈ Icc s t) (hab : a ≤ b) :
    ‖r.v b-r.v a‖ ≤ e * (A.V * (1 + (e*s)⁻¹)) * (b-a) := by
  have hs : 0 < s := (by norm_num : (0:ℝ)<2).trans_le w.start
  have he := h.he.1
  have hV := A.hV
  have hx : ∀ y ∈ Ioc a b, y ∈ Icc s t :=
    fun _ hy => ⟨ha.1.trans hy.1.le,hy.2.trans hb.2⟩
  choose! V hd _hp _hl hbd using fun y hy =>
    h.slow_velocity A w.eps (w.inRun (hx y hy)) (w.start.trans (hx y hy).1)
  refine norm_sub_le_of_left_deriv (f' := fun y => e • V y) hab (by positivity)
    ((h.stopped.mild le_rfl).2.2.1.mono (Icc_subset_Icc (w.inRun ha).1.le (w.inRun hb).2))
    hd ?_
  intro y hy
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
  exact mul_le_mul_of_nonneg_left ((hbd y hy).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (inv_anti₀ (mul_pos he hs)
      (mul_le_mul_of_nonneg_left (hx y hy).1 he.le))) hV.le)) he.le

def movingReference (ip : IncomingParams p) (n : ℕ) (r : Run) (e a : ℝ) :=
  coefficients p (e • incomingR ip.rp.fc n (r.v a))

lemma OuterWindow.reference (w : OuterWindow A n r e s t k N)
    (h : Entry S J q₀ n e x z r) {a b : ℝ} (ha : a ∈ Icc s t)
    (hb : b ∈ Icc s t) (hab : a ≤ b) :
    ‖movingReference ip n r e a-movingReference ip n r e b‖ ≤ motionCost A k e s * (b-a) := by
  have hm := w.motion h ha hb hab
  rw [norm_sub_rev] at hm
  have hh := ((w.domain a ha).R_lip (w.domain b hb) A (w.lap h ha) (w.lap h hb)).trans
    (mul_le_mul_of_nonneg_left hm (mul_nonneg A.Rlip_nonneg (by positivity)))
  rw [movingReference,movingReference,← map_sub,coefficients_norm,← smul_sub]
  refine (energy_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.he.1]
  exact (mul_le_mul_of_nonneg_left hh h.he.1.le).trans_eq (by unfold motionCost; ring)

lemma OuterWindow.continuous_ref (w : OuterWindow A n r e s t k N)
    (h : Entry S J q₀ n e x z r) :
    ContinuousOn (movingReference ip n r e) (Icc s t) := by
  suffices LipschitzOnWith ⟨motionCost A k e s,motionCost_nonneg A k h.he.1 w.start⟩
      (movingReference ip n r e) (Icc s t) from this.continuousOn
  refine lipschitzOnWith_iff_norm_sub_le.mpr fun a ha b hb => ?_
  rcases le_total a b with hab|hab
  · rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hab)]
    exact w.reference h ha hb hab
  · rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab),norm_sub_rev]
    exact w.reference h hb ha hab

end FoldExit.Incoming
