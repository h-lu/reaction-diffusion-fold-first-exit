module

public import Solution.Estimate.CommonConstants

@[expose] public section

/-! # Transfer of the positive-parameter estimates to all clauses of Theorem 2.3 -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Estimate
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {D : Box} {n k j d : ℕ} {m : Family} {x y : Input}
    {u v w : Exit} {α β s t c C e E r K L M : ℝ} {a b : Terms} {A : Airy} {F : ℕ → Input → Exit}
open FoldExit.Observation
variable {o : Obs} {N : ℕ}

/-- The two high-frequency estimates used at a fixed rank and parameter. -/
structure Bounds (p : Model) (D : Box) (m : Family) (n d : ℕ) (e s C : ℝ) : Prop where
  pair : separated p n m e (ball p D) (s*resolution p n d e)
  exit : ∀ x ∈ ball p D, size (actual n m e x-actual 0 m e x) ≤ C*resolution p n d e
  path : ∀ j ≤ 1, ∀ x ∈ ball p D,
    sync p n m j e x ≤ C*(tail p n j+min 1 (resolution p n d e/e))

lemma Bounds.all_upper (h : Bounds p D m n d e s C) (o : Obs) (hx : x ∈ ball p D) :
    discrepancy p n m o e x ≤ C*scale p n d e true o := by
  cases o
  · exact (time _).trans (h.exit x hx)
  · exact ((le_add_of_nonneg_left (abs_nonneg _)).trans
      (le_add_of_nonneg_right (norm_nonneg _))).trans (h.exit x hx)
  · exact h.exit x hx
  · exact h.path 0 zero_le_one x hx
  exact h.path 1 le_rfl x hx

lemma Bounds.time_witness (h : Bounds p D m n d e s C)
    (hL : 0 < p.L) (hu : realizes p D m E) (he : e ∈ Ioo 0 E) :
    ∃ x ∈ ball p D, s/2*resolution p n d e ≤ discrepancy p n m .time e x := by
  rw [div_mul_eq_mul_div]
  exact h.pair.time hL hu he (Subset.refl _)

theorem sharp_from_bounds (ha : admissible p) (hr : 0 < D.r) (hd : 0 < D.δ) (hp : 0 < D.ρ)
    (hu : realizes p D m E) (hex : expansion p D m A F E)
    (hrise : ∀ e ∈ Ioo 0 E, riseWindow p D m e)
    (hs : 0 < s) (hC : 0 < C) (hN : 0 < N)
    (hb : ∀ n ≥ N, ∀ e ∈ Ioo 0 E, Bounds p D m n d e s C) :
    sharp p D m E d := by
  refine ⟨lower D s,lower_pos hp hr hs,C,hC,N,hN,?_⟩
  intro n hn
  have ht := eventually_mem_set.mpr (Ioo_mem_nhdsGT hu.1)
  refine ⟨⟨fun x hx => time_upper hex hu.1 hx
    (ht.mono fun e he => (hb n hn e he).all_upper .time hx),?_⟩,?_⟩
  · obtain ⟨x,hx,hx'⟩ := time_lower (n:=n) (d:=d) hex hu.1 (half_pos hs)
      (ht.mono fun e he => (hb n hn e he).time_witness ha.1 hu he)
    have hl : lower D s ≤ s/2/2 := (min_le_left _ _).trans_eq (by ring)
    exact ⟨x,hx,(mul_le_mul_of_nonneg_right hl (rate_pos p n d).le).trans hx'⟩
  intro e he
  have h := hb n hn e he
  have hw := h.time_witness ha.1 hu he
  exact ⟨fun o => ⟨fun _ hx => h.all_upper o hx,all_lower ha.2.1 hu he hr hd hp
    (hN.trans_le hn) (hrise e he) hs hw o⟩,
    predict ha.1 hu he hs h.pair (fun _ hx => h.all_upper .time hx)⟩

end FoldExit.Estimate
