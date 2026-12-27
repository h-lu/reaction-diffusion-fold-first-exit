module

public import Solution.Inner.FixedEntry

@[expose] public section

/-! # A common compact interval of distances to the first Airy zero -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}

def radius := 4*standardAiry.ζ+64

lemma radius_large : 64 ≤ radius := by
  unfold radius
  linarith only [standardAiry_ζ_pos]

lemma radius_pos : 0 < radius := by linarith only [radius_large]

lemma beta_lower (hk : 1/4 ≤ k) (hν : 3/8 ≤ ν₀) : 1/4 ≤ betaOf k ν₀ := by
  have hp : 0 < k := by linarith only [hk]
  have hn : 0 < ν₀ := by linarith only [hν]
  by_contra! h
  have ht := pow_lt_pow_left₀ h (betaOf_pos hp hn).le (by decide : 3 ≠ 0)
  rw [betaOf_cube hp hn] at ht
  nlinarith only [ht,hk,hν]

lemma pole_radius (h : q.bounded K) : q.pole+64 ≤ radius := by
  have hb := beta_lower h.fold.1 h.drift.1
  have he : q.pole ≤ 4*standardAiry.ζ :=
    (div_le_iff₀ (betaOf_pos h.kpos h.npos)).mpr (by
      linarith only [mul_le_mul_of_nonneg_left hb standardAiry_ζ_pos.le])
  unfold radius
  linarith only [he]

lemma pole_bounds (h : q.bounded K) (hs : s ∈ Ico (-64) q.pole) :
    q.pole-s ∈ Ioc (0:ℝ) radius ∧ |s| ≤ radius := by
  have hl := pole_radius h
  exact ⟨⟨sub_pos.mpr hs.2,by linarith only [hs.1,hl]⟩,abs_le.mpr
    ⟨by linarith only [hs.1,radius_large],by linarith only [hs.2,hl]⟩⟩

end FoldExit.Inner
