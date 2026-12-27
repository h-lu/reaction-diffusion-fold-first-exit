module

public import Solution.Analytic.GraphSize

@[expose] public section

/-! # An exponential tail for the full graph on an outward interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
variable {p : Model} {n k j l : ℕ} {r t s a b c R M A C L K : ℝ} {u v w y : X}
variable {g : Chart} {gp : GraphParams p} {fc : FoldChartParams p} {B : Box}
  {α β D Y : ℝ} {f d : ℝ → X} {o : ℝ → ℝ}
variable {hL : 0 < p.L}
variable {δ m : ℝ}

structure SmallArc (hL : 0 < p.L) (gp : GraphParams p) (v : X) (α β r δ : ℝ) : Prop
    extends Arc hL gp v α β where
  nonneg : 0 ≤ r
  narrow : ∀ a ∈ Icc α β, |a| ≤ δ
  data : strip r δ v

lemma SmallArc.start (q : SmallArc hL gp v α β r δ) (h : Size gp δ A C)
    (ha : a ∈ Icc α β) : ‖U hL gp 0 v a‖ ≤ A := by
  have hv := (norm_Q_le v).trans (q.data.norm q.nonneg)
  refine (norm_add_le (flat a) (graphFluct p hL gp 0 a v)).trans ?_
  rw [Spectral.norm_flat]
  exact (add_le_add (q.narrow a ha) ((norm_graphFluct_le_Q hL gp 0 a q.inside).trans
    (mul_le_mul_of_nonneg_left hv gp.hC_v_pos.le))).trans h.start

lemma SmallArc.source (q : SmallArc hL gp v α β r δ) (h : Size gp δ A C)
    (ht : 0 ≤ t) (ha : a ∈ Icc α β) (hu : ‖boost r t (U hL gp 0 v a)‖ ≤ 2*A) :
    ‖boost r t (force hL gp 0 v a)‖ ≤ C*(2*A)^2+δ := by
  have hs : safe p 0 (U hL gp 0 v a) v := (invariantAt_graphChart hL gp 0 (q.mean a ha) q.slow).2.2.2.1
  have hf : force hL gp 0 v a = rawNonlin p (U hL gp 0 v a) v-v := by
    rw [rawNonlin_eq_F0_add hL hs.1,add_sub_cancel_right]
  have hv := q.data t ht
  rw [hf,map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (h.analytic r q.nonneg t ht _ le_rfl _ _ hu
    (hv.trans (h.small.trans (by linarith only [h.pos])))) hv)

lemma SmallArc.improve (q : SmallArc hL gp v α β r δ) (h : Size gp δ A C)
    (ht : 0 ≤ t) (hs : t ≤ s + Real.log 2)
    (hu : ∀ a ∈ Icc α β, ‖boost r s (U hL gp 0 v a)‖ ≤ A) :
    ∀ a ∈ Icc α β, ‖boost r t (U hL gp 0 v a)‖ ≤ A := by
  have hf := q.weighted r t (add_nonneg (mul_nonneg h.cost.le (sq_nonneg (2*A))) h.radius.le)
    (fun a ha => q.source h ht ha ((boost_step r hs _).trans (by gcongr; exact hu a ha)))
  intro a ha
  have he : U hL gp 0 v a = flat a + Q (U hL gp 0 v a) := by
    rw [Q,show avg (U hL gp 0 v a) = a from avg_graphU hL gp 0 a q.inside,add_sub_cancel]
  rw [he,map_add,boost_flat r ht]
  apply (norm_add_le _ _).trans
  rw [Spectral.norm_flat]
  exact (add_le_add (q.narrow a ha) (hf a ha)).trans h.improve

theorem SmallArc.fields (q : SmallArc hL gp v α β r δ) (h : Size gp δ A C)
    (ha : a ∈ Icc α β) : strip r A (U hL gp 0 v a) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb (n : ℕ) : ∀ t ≥ (0:ℝ), t ≤ n * Real.log 2 →
      ∀ a ∈ Icc α β, ‖boost r t (U hL gp 0 v a)‖ ≤ A := by
    induction n with
    | zero =>
      intro t ht ht' b hb
      simp only [Nat.cast_zero,zero_mul] at ht'
      rw [le_antisymm ht' ht,boost_zero q.nonneg]
      exact q.start h hb
    | succ n ih =>
      intro t ht ht'
      rw [Nat.cast_succ,add_mul,one_mul] at ht'
      exact q.improve h ht ht' (ih _ (by positivity) le_rfl)
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (t / Real.log 2)
  exact hb n t ht ((div_lt_iff₀ hl).mp hn).le a ha

theorem SmallArc.forcing (q : SmallArc hL gp v α β r δ) (h : Size gp δ A C)
    (ha : a ∈ Icc α β) : strip r (C*(2*A)^2+δ) (force hL gp 0 v a) :=
  fun t ht => q.source h ht ha ((q.fields h ha t ht).trans (by linarith only [h.pos]))

end FoldExit.Analytic
