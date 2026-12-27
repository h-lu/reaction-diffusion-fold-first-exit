module

public import Solution.PoleData.UnitModes

@[expose] public section

/-! # A linear formula for the pole limit on the unit scale -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.PoleData
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp FoldExit.CoeffError
open MeasureTheory
variable {q q' : ScalarData} {k μ t s r c m d b A C M K L x y : ℝ}
variable {ι : Type} {s₀ a₁ a₂ b₁ b₂ : ι → ℝ} {Q Q' : ι → ScalarData}

structure Modes where
  cube : ℝ
  time : ℝ
  log : ℝ
  source : ℝ
  cube_limit : (unit 1 0 0 0).poleLimit cube
  time_limit : (unit 0 1 0 0).poleLimit time
  log_limit : (unit 0 0 1 0).poleLimit log
  source_limit : (unit 0 0 0 1).poleLimit source

lemma unit_exists (c m d b : ℝ) : ∃ A, (unit c m d b).poleLimit A :=
  (scalar_polePart_exists (c := c) (mixed := m) (aPsi := d)
    (pval := b) (χ := 0) one_pos one_pos).exists

lemma modes_exist : Nonempty Modes := by
  obtain ⟨C,hC⟩ := unit_exists 1 0 0 0
  obtain ⟨M,hM⟩ := unit_exists 0 1 0 0
  obtain ⟨D,hD⟩ := unit_exists 0 0 1 0
  obtain ⟨B,hB⟩ := unit_exists 0 0 0 1
  exact ⟨⟨C,M,D,B,hC,hM,hD,hB⟩⟩

def Modes.evaluate (u : Modes) (c m d b : ℝ) := c*u.cube + m*u.time + d*u.log + b*u.source

lemma Modes.limit (u : Modes) (c m d b : ℝ) :
    (unit c m d b).poleLimit (u.evaluate c m d b) := by
  have ha := u.cube_limit
  have hm := u.time_limit
  have hd := u.log_limit
  have hb := u.source_limit
  simp only [ScalarData.poleLimit,ScalarData.pole,unit] at ha hm hd hb
  have ht := (((ha.const_mul c).add (hm.const_mul m)).add (hd.const_mul d)).add (hb.const_mul b)
  exact ht.congr' (eventually_mem_nhdsWithin.mono fun s hs => (clock_split hs c m d b).symm)

end FoldExit.PoleData
