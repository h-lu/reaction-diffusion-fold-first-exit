module

public import Solution.Inner.FoldTaylor

@[expose] public section

/-! # A rank-independent quadratic lower bound up to a small section -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {fc : FoldChartParams p} {n : ℕ} {z : Contact}
    {C r : ℝ} {v w : X} {B : Box} {c : ℝ}

lemma cubic_gap {u k : ℝ} (hk : 1/4 ≤ k) (hc : |c| ≤ C)
    (hr : r ∈ Icc (0:ℝ) 1) (hs : C*r ≤ 1/16)
    (h : |u-k*r^2-c*r^3| ≤ C*r^4) :
    |u-k*r^2| ≤ 2*C*r^3 ∧ r^2/8 ≤ u := by
  have hC := (abs_nonneg c).trans hc
  have h₁ : |u-k*r^2| ≤ 2*C*r^3 := by
    have h₂ : |c*r^3| ≤ C*r^3 := by
      rw [abs_mul,abs_pow,abs_of_nonneg hr.1]
      exact mul_le_mul_of_nonneg_right hc (pow_nonneg hr.1 _)
    have h₃ : C*r^4 ≤ C*r^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.1 hr.2 (by decide)) hC
    linarith only [(abs_sub_abs_le_abs_sub (u-k*r^2) (c*r^3)).trans h,h₂,h₃]
  refine ⟨h₁,?_⟩
  linarith only [(abs_le.mp h₁).1,mul_le_mul_of_nonneg_right hk (sq_nonneg r),
    mul_le_mul_of_nonneg_right hs (sq_nonneg r)]

def smallSection (C ρ : ℝ) : Prop := 2*ρ ≤ 1 ∧ C*(2*ρ) ≤ 1/16

lemma section_level (H : VelocityBounds fc C) :
    ∃ l > (0:ℝ), ∀ ρ ∈ Ioo 0 l, smallSection C ρ := by
  have hC := zero_lt_one.trans_le H.one
  refine ⟨min (1/2) (1/(32*C)),by positivity,?_⟩
  intro ρ hρ
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hρ.2
  exact ⟨by linarith only [ha],by linarith only [(lt_div_iff₀ (by positivity)).mp hb]⟩

lemma FoldPoint.lower (h : FoldPoint fc n z) (H : VelocityBounds fc C)
    (hB : chartOK p n (buildChart fc n) B)
    (ha : |critical (buildChart fc n) z| ≤ B.ρ/4)
    (hρ : smallSection C B.ρ)
    (hr : r ∈ Icc 0 (B.ρ-critical (buildChart fc n) z)) :
    let g := buildChart fc n
    let u := speed p n g (critical g z+r) z.v
    |u-κ p n g z*r^2| ≤ 2*C*r^3 ∧ r^2/8 ≤ u := by
  have h₁ := abs_le.mp ha
  have h₂ : r ≤ 2*B.ρ := by linarith only [hr.1,hr.2,h₁.1,h₁.2]
  have h₃ : B.ρ < fc.A_c := (le_max_left _ _).trans_lt hB.1
  have h₄ : B.ρ < fc.fb.gp.A_g :=
    (by linarith only [h₃,fc.hA_eq,fc.fb.hA₀_pos] : B.ρ < fc.fb.A₀).trans_le fc.fb.hA₀_le
  have ht : |critical (buildChart fc n) z + r| < fc.fb.gp.A_g := by
    apply abs_lt.mpr
    constructor <;> linarith only [h₄,hr.1,hr.2,h₁.1,h₁.2]
  obtain ⟨hk,hc,_⟩ := h.constants H
  exact cubic_gap hk.1 hc ⟨hr.1,h₂.trans hρ.1⟩
    ((mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans H.one)).trans hρ.2) (h.pure H ht)

end FoldExit.Inner
