module

public import Solution.Inner.RatioLog

@[expose] public section

/-! # Relative Taylor estimates at the first zero -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {k ν₀ c m d b χ K e a s t r L C : ℝ} {q : ScalarData}
variable {x y z v P D N A T : ℝ}

def zeroCost (C T : ℝ) := T*C^4

lemma zero_division (hc : 0 < C) (ht : 0 < T) (hr : 0 < r)
    (hy : 0 < y) (hc' : r ≤ C*y) (hb : b ∈ Ioc 0 C)
    (hx : |x-y| ≤ T*(b*r)^3) :
    |x/y-1| ≤ zeroCost C T*r^2 := by
  rw [div_sub_one hy.ne',abs_div,abs_of_pos hy,div_le_iff₀ hy]
  refine hx.trans ?_
  have := hb.1
  calc T*(b*r)^3 ≤ T*(C*r)^3 := by gcongr; exact hb.2
    _ = T*C^3*r^2*r := by ring
    _ ≤ T*C^3*r^2*(C*y) := by gcongr
    _ = _ := by unfold zeroCost; ring

def TaylorAt (T D : ℝ) : Prop :=
  ∀ z ∈ Icc (-standardAiry.ζ) (-standardAiry.ζ + D),
    |standardAiry.ai z-slopeAi*(z+standardAiry.ζ)| ≤ T*(z+standardAiry.ζ)^3 ∧
    |deriv standardAiry.ai z-slopeAi| ≤ T*(z+standardAiry.ζ)^2

lemma PoleControl.at_zero (h : PoleControl q C) (u : q.bounded K) (ht : 0 < T)
    (j : TaylorAt T D) (hs : s ∈ Ico (-64) q.pole) (hd : C*(q.pole-s) ≤ D) :
    let r := q.pole-s
    |slopeAi*betaOf q.k q.ν*r/q.Y s-1| ≤ zeroCost C T*r^2 ∧
    |q.k*r*q.W s-1| ≤ 2*zeroCost C T*r^2 := by
  intro r
  let b := betaOf q.k q.ν
  let z := -b*s
  have hb : 0 < b := betaOf_pos u.kpos u.npos
  have hr : 0 < r := sub_pos.mpr hs.2
  have ha : z+standardAiry.ζ = b*r := by
    have hx : -standardAiry.ζ+b*r=z := pole_argument u s
    linarith only [hx]
  obtain ⟨h₀,h₁⟩ := j z ⟨by linarith only [ha,mul_pos hb hr],
    by linarith only [ha,mul_le_mul_of_nonneg_right (show b ≤ C from h.freq) hr.le,
      show C*r ≤ D from hd]⟩
  rw [ha] at h₀ h₁
  have hy : 0 < q.Y s := yFun_pos u.kpos u.npos hs.2
  have hf := zero_division (x := slopeAi*b*r) h.pos ht hr hy (h.values s hs).1 (show b ∈ Ioc 0 C from ⟨hb,h.freq⟩)
  have hv := hf (by rw [mul_assoc,abs_sub_comm]; exact h₀)
  refine ⟨hv,?_⟩
  change |q.k*r*(b/q.k*(deriv standardAiry.ai z/q.Y s))-1| ≤ _
  have hk := u.kpos
  rw [show q.k*r*(b/q.k*(deriv standardAiry.ai z/q.Y s)) =
    (b*r*(deriv standardAiry.ai z-slopeAi)+slopeAi*b*r)/q.Y s by field_simp; ring,
    add_div,add_sub_assoc]
  have h₂ : |b*r*(deriv standardAiry.ai z-slopeAi)/q.Y s| ≤ zeroCost C T*r^2 := by
    rw [abs_div,abs_mul,abs_of_pos (mul_pos hb hr),abs_of_pos hy,div_le_iff₀ hy]
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    have hc := h.pos
    calc b*r*(T*(b*r)^2) ≤ C*r*(T*(C*r)^2) := by gcongr <;> exact h.freq
      _ = T*C^3*r^2*r := by ring
      _ ≤ T*C^3*r^2*(C*q.Y s) := mul_le_mul_of_nonneg_left (h.values _ hs).1 (by positivity)
      _ = _ := by unfold zeroCost; ring
  exact (abs_add_le _ _).trans ((add_le_add h₂ hv).trans_eq (by ring))

end FoldExit.Inner
