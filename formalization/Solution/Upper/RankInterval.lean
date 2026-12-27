module

public import Solution.Upper.FiniteUpper

@[expose] public section

/-! # Filling in finitely many ranks on a common parameter interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Upper
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError FoldExit.Transport
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T e σ L c r δ : ℝ} {x : Input} {U : Set Input}
  {i j n N l d : ℕ} {h : Setup ip B m E b θ I} {P : Paths h l e σ}
  {G₀ : SpatialWindow ip} {H : OperatorWindow ip} {f : ℕ → Input → Exit} {A₀ : Airy}

lemma crude_exit (h : Setup ip B m E b θ I) (n : ℕ) (hx : x ∈ ball p B)
    (he : e ∈ Ioo 0 E) : size (actual n m e x) ≤ 2*B.b+ip.R_inc+ip.R_inc := by
  have ho := h.H.entry n x hx e he
  obtain ⟨hu,hv⟩ := ho.small_fields _ (right_mem_Icc.mpr ho.stopped.pos.le)
  change |e*(m.run n e x).t|+_+_ ≤ _
  rw [abs_of_pos (mul_pos he.1 ho.stopped.pos)]
  exact add_le_add (add_le_add ho.stopped.time hv.le) hu.le

def tests (p : Model) (B : Box) (b E' : ℝ) :=
  {z : Input × ℝ | z.1 ∈ ball p B ∧ LocalFlow.tiny p B.b b z.1 ∧ z.2 ∈ Ioo 0 E'}

def exitBound (p : Model) (B : Box) (m : Family) (b E' : ℝ) (I : Leakage.Branch) (l : ℕ) (M : ℝ) :=
  ∀ n > 0, ∀ x ∈ ball p B, LocalFlow.tiny p B.b b x → ∀ e ∈ Ioo 0 E',
    size (actual n m e x-actual 0 m e x) ≤ M*(1/q p n^l+Leakage.entryRate p n e I)

theorem rank_interval (h : Setup ip B m E b θ I) (Q : PassageBox ip B m E)
    (G₀ : SpatialWindow ip) (H : OperatorWindow ip) (l : ℕ) :
    ∃ E' ∈ Ioc 0 E, ∃ M > (0:ℝ), exitBound p B m b E' I l M := by
  obtain ⟨C,hC,hb⟩ := bounded_clocks h.H h.smooth 2
  obtain ⟨K,hK,hv⟩ := valid_eventually h Q G₀ H l
  obtain ⟨a,ha,h₁⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h.H.hE).mp hv
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Leakage.large_eventually ip.rp.fc.fb.hL)
  let E' := min E a
  let J := tests p B b E'
  let cost := 2*B.b+ip.R_inc+ip.R_inc
  let err := fun n (i : J) => size (actual n m i.val.2 i.val.1-actual 0 m i.val.2 i.val.1)
  let w := fun n (i : J) => 1/q p n^l+Leakage.entryRate p n i.val.2 I
  have valid : ∀ i : J, Valid h l i.val.2 K := fun i =>
    h₁ ⟨i.property.2.2.1,i.property.2.2.2.trans_le (min_le_right _ _)⟩
  refine ⟨E',⟨lt_min h.H.hE ha,min_le_left _ _⟩,?_⟩
  suffices ∃ M > (0:ℝ), ∀ n > 0, ∀ i, err n i ≤ M*w n i by
    obtain ⟨M,hM,h⟩ := this
    exact ⟨M,hM,fun n hn x hx ht e he => h n hn ⟨(x,e),hx,ht,he⟩⟩
  have hp : 0 < cost := by have := h.H.hb.1; have := ip.hR_inc_pos; unfold cost; positivity
  refine pad_ranks (N := N) p l (C := cost+cost) (add_pos hp hp) (K := K*(C+1))
    (by positivity) ?_ ?_ ?_
  · intro n _ i
    exact (Estimate.sub_triangle _ _).trans (add_le_add
      (crude_exit h n i.property.1 (valid i).param) (crude_exit h 0 i.property.1 (valid i).param))
  · intro n _ i
    exact le_add_of_nonneg_right (Leakage.entryRate_pos p n (valid i).param.1 I).le
  intro n hn hn' i
  have ha' : amplitude p n l i.val.2 I C ≤ (C+1)*w n i := by
    have ht := Leakage.entryRate_pos p n (valid i).param.1 I
    have hh := mul_pos hC (one_div_pos.mpr (pow_pos (q_pos p n) l))
    unfold amplitude w
    linarith only [ht,hh]
  let h' := (valid i).paths (hN n hn) hC.le (hb n hn') ⟨trivial,i.property.1⟩ i.property.2.1 ha'
  rw [mul_assoc]
  exact ((valid i).bound h').1

end FoldExit.Upper
