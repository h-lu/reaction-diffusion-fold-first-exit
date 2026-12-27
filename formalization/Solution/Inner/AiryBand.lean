module

public import Solution.Inner.AiryEntry

@[expose] public section

/-! # A bounded family of scalar Airy data -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {k ν₀ c m d b χ K e a s t y : ℝ}

structure Band (k ν₀ c m d b χ K : ℝ) : Prop where
  one : 1 ≤ K
  fold : k ∈ Icc (1/4) K
  drift : ν₀ ∈ Icc (3/8) 3
  cubic : |c| ≤ K
  mixed : |m| ≤ K
  slope : |d| ≤ K
  field : |b| ≤ K
  source : |χ| ≤ K

lemma Band.pos (u : Band k ν₀ c m d b χ K) : 0 < K := zero_lt_one.trans_le u.one
lemma Band.kpos (u : Band k ν₀ c m d b χ K) : 0 < k := by linarith only [u.fold.1]
lemma Band.npos (u : Band k ν₀ c m d b χ K) : 0 < ν₀ := by linarith only [u.drift.1]
lemma Band.delay (u : Band k ν₀ c m d b χ K) : 0 < delayOf k ν₀ :=
  div_pos standardAiry_ζ_pos (betaOf_pos u.kpos u.npos)

lemma Band.before (u : Band k ν₀ c m d b χ K) (hs : s ≤ 0) : s < delayOf k ν₀ :=
  hs.trans_lt u.delay

lemma Band.ratio (u : Band k ν₀ c m d b χ K) : Real.sqrt (ν₀/k) ≤ 4 := by
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by norm_num,(div_le_iff₀ u.kpos).mpr (by linarith only [u.fold.1,u.drift.2])⟩

lemma Band.root (u : Band k ν₀ c m d b χ K) :
    Real.sqrt (k*ν₀) ∈ Icc (1/4) (4*K) := by
  refine ⟨Real.le_sqrt_of_sq_le (by nlinarith only [u.fold.1,u.drift.1]),?_⟩
  rw [root_ratio u.kpos u.npos,mul_comm (4:ℝ)]
  exact mul_le_mul u.fold.2 u.ratio (Real.sqrt_nonneg _) u.pos.le

lemma band_y_deriv (hk : 0 < k) (hν : 0 < ν₀) (hs : s < delayOf k ν₀) :
    HasDerivAt (fun x => yFun k ν₀ x ^ 2) (-2*k*wFun k ν₀ s * yFun k ν₀ s ^ 2) s := by
  have hy := yFun_pos hk hν hs
  refine ((hasDerivAt_yFun k ν₀ s).pow 2).congr_deriv ?_
  norm_num [wFun]
  field_simp

end FoldExit.Inner
