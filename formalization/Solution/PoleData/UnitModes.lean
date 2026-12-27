module

public import Solution.ExitData.ReadoutComparison

@[expose] public section

/-! # Linearity of the normalized Airy clock in its four independent sources -/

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

def unit (c m d b : ℝ) : ScalarData := ⟨1,1,c,m,d,b,0⟩

def reference (c m d b : ℝ) :=
  scalarIntegrand 1 1 c m d b 0

lemma reference_integrable (hs : s < delayOf 1 1) (c m d b : ℝ) :
    IntegrableOn (reference c m d b) (Iic s) :=
  scalarIntegrand_integrableOn_Iic one_pos one_pos hs

lemma reference_split (c m d b t : ℝ) :
    reference c m d b t =
      c * reference 1 0 0 0 t + m * reference 0 1 0 0 t +
      d * reference 0 0 1 0 t + b * reference 0 0 0 1 t := by
  simp only [reference,scalarIntegrand,rFun]
  ring

abbrev primitive (c m d b s : ℝ) := ∫ t in Iic s, reference c m d b t

lemma primitive_split (hs : s < delayOf 1 1) (c m d b : ℝ) :
    primitive c m d b s =
      c * primitive 1 0 0 0 s + m * primitive 0 1 0 0 s +
      d * primitive 0 0 1 0 s + b * primitive 0 0 0 1 s := by
  have hc := (reference_integrable hs 1 0 0 0).const_mul c
  have hm := (reference_integrable hs 0 1 0 0).const_mul m
  have hd := (reference_integrable hs 0 0 1 0).const_mul d
  have hb := (reference_integrable hs 0 0 0 1).const_mul b
  unfold primitive
  conv_lhs => arg 2; ext t; rw [reference_split]
  erw [integral_add ((hc.add hm).add hd) hb,integral_add (hc.add hm) hd,integral_add hc hm]
  simp only [integral_const_mul]

lemma clock_split (hs : s < delayOf 1 1) (c m d b : ℝ) :
    inverseClock (unit c m d b) s =
      c * inverseClock (unit 1 0 0 0) s + m * inverseClock (unit 0 1 0 0) s +
      d * inverseClock (unit 0 0 1 0) s + b * inverseClock (unit 0 0 0 1) s := by
  simp only [inverseClock,ScalarData.W,ScalarData.Z,zFun,unit]
  have he := primitive_split hs c m d b
  unfold primitive reference at he
  rw [he]
  simp only [div_eq_mul_inv]
  ring

end FoldExit.PoleData
