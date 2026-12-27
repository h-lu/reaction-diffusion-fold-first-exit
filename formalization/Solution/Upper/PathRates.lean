module

public import Solution.Upper.PropagationData

@[expose] public section

/-! # Uniform and compact comparisons on the entire common time interval -/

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

def constant (h : Setup ip B m E b θ I) (K : ℝ) :=
  max (syncCost (LocalFlow.dissipation p B.b) h.L) (2*K)

lemma constant_pos (h : Setup ip B m E b θ I) (hK : 0 < K) :
    0 < constant h K := (by positivity : 0 < 2*K).trans_le (le_max_right _ _)

structure Estimates (p : Model) (m : Family) (n d : ℕ) (e : ℝ) (x : Input)
    (cap : Bool) (M : ℝ) : Prop where
  exit : size (actual n m e x-actual 0 m e x) ≤ M*resolution p n d e
  path : ∀ j ≤ 1, sync p n m j e x ≤ M*(tail p n j +
    if cap then min 1 (resolution p n d e/e) else resolution p n d e/e)

lemma Estimates.all {cap : Bool} (hb : Estimates p m n d e x cap M) (o : Obs) :
    discrepancy p n m o e x ≤ M*scale p n d e cap o := by
  cases o
  · exact (Estimate.time _).trans hb.exit
  · exact ((le_add_of_nonneg_left (abs_nonneg _)).trans
      (le_add_of_nonneg_right (norm_nonneg _))).trans hb.exit
  · exact hb.exit
  · exact hb.path 0 zero_le_one
  exact hb.path 1 le_rfl

lemma saturated {cap : Bool} (ht : cap = true → 1 ≤ c) (e s : ℝ) :
    min 1 (c*s/e) ≤ c*(if cap then min 1 (s/e) else s/e) := by
  rw [mul_div_assoc]
  cases cap
  · exact min_le_right _ _
  simp only [↓reduceIte]
  rcases le_total 1 (s/e) with h₁|h₁
  · rw [min_eq_left h₁,mul_one]
    exact (min_le_left _ _).trans (ht rfl)
  rw [min_eq_right h₁]
  exact min_le_right _ _

lemma Valid.estimate {cap : Bool} (v : Valid h l e K) (hK : 0 < K) (hi : I.idx = some d)
    (hc : 0 ≤ C) (hc' : C ≤ c) (ht : cap = true → 1 ≤ c)
    (hn : Leakage.Large p n) (hb : tailEstimate p B m E U (p.h-1) 2 n C)
    (hx : x ∈ U ∩ ball p B) (hy : LocalFlow.tiny p B.b b x)
    (hs : 1/q p n^l ≤ (c-C)*resolution p n d e) :
    Estimates p m n d e x cap (constant h K*c) := by
  let R := resolution p n d e
  have hp := Estimate.resolution_pos p n d v.param.1.le
  have ha : amplitude p n l e I C ≤ c*R := by
    rw [amplitude,Leakage.entryRate_eq hi]
    exact (add_le_add le_rfl hs).trans_eq (by unfold R; ring)
  let P := v.paths hn hc hb hx hy ha
  obtain ⟨h₁,h₂⟩ := v.bound P
  have h₃ : 2*K ≤ constant h K := le_max_right _ _
  have h₄ := constant_pos h hK
  have h₅ := hc.trans hc'
  refine ⟨h₁.trans ?_,?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right ((by linarith only [hK] : K ≤ 2*K).trans h₃) (mul_nonneg h₅ hp.le)
  intro j hj
  let w := if cap then min 1 (R/e) else R/e
  have hw : 0 ≤ w := by
    have hr := (div_pos hp v.param.1).le
    exact by unfold w; split; exact le_min zero_le_one hr; exact hr
  have hj' := (Estimate.tail_pos p n j).le
  apply sync_path P hi hj h₂
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _ : syncCost _ _ ≤ constant h K) hc' hc h₄.le) hj').trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hw) (mul_nonneg h₄.le h₅))
  rw [← mul_assoc]
  refine (mul_le_mul h₃ (saturated ht e R)
    (le_min zero_le_one (div_nonneg (mul_nonneg h₅ hp.le) v.param.1.le)) h₄.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hj') (mul_nonneg h₄.le h₅)

end FoldExit.Upper
