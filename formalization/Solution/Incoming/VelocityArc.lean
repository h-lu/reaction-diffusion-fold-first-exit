module

public import Solution.Incoming.FieldExpansion

public section

/-! # From the field equation to the differentiated velocity in each mode -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {s t T y B M d : ℝ} {q : X} {V : ℝ → X}

lemma lap_velocity {u f : X} (h : lap p u (q-f)) (j : ℕ) :
    q j = -μ p j * u j + f j := by
  have h₁ := h j
  rw [lp.coeFn_sub,Pi.sub_apply] at h₁
  exact sub_eq_iff_eq_add.mp h₁

lemma lap_velocity_deriv {u f : ℝ → X} {R : X} (hy : y ∈ Ioo s T)
    (hl : ∀ x ∈ Icc s T, lap p (u x) (V x-f x))
    (hd : HasDerivWithinAt u (V y) (Iic y) y)
    (hf : HasDerivWithinAt f ((2*Real.sqrt (T-y))⁻¹ • q + R) (Iic y) y)
    (j : ℕ) :
    HasDerivWithinAt (fun x => V x j)
      (-μ p j * V y j + (2*Real.sqrt (T-y))⁻¹*q j + R j) (Iic y) y := by
  let e : X →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 j
  have hv := (e.hasFDerivAt.comp_hasDerivWithinAt y hd).const_mul (-μ p j)
  have h₁ := hv.add (e.hasFDerivAt.comp_hasDerivWithinAt y hf)
  have h₂ : HasDerivWithinAt (fun x => -μ p j * u x j + f x j)
      (-μ p j * V y j + (2*Real.sqrt (T-y))⁻¹*q j + R j) (Iic y) y := by
    rw [add_assoc]
    exact h₁
  apply HasDerivWithinAt.mono_of_mem_nhdsWithin _
    (Icc_mem_nhdsLE_of_mem (right_mem_Ioc.mpr hy.1))
  exact (h₂.mono (Icc_subset_Iic_self)).congr
    (fun x hx => lap_velocity (hl x ⟨hx.1,hx.2.trans hy.2.le⟩) j)
    (lap_velocity (hl y (Ioo_subset_Icc_self hy)) j)

lemma velocity_arc {u f : ℝ → X}
    (hc : ContinuousOn u (Icc s T)) (hf : ContinuousOn f (Icc s T))
    (hl : ∀ y ∈ Icc s T, lap p (u y) (V y-f y))
    (hm : ∀ y ∈ Icc s T, ‖V y‖ ≤ M)
    (hd : ∀ y ∈ Ioo s T, HasDerivWithinAt u (V y) (Iic y) y)
    (hq : ∀ r, 0 ≤ r → ‖heat p r q - q‖ ≤ Real.sqrt r * B)
    (hr : ∀ y ∈ Ioo s T, ∃ R : X, ‖R‖ ≤ M ∧
      HasDerivWithinAt f ((2*Real.sqrt (T-y))⁻¹ • q + R) (Iic y) y) :
    VelocityArc p V q s T B M := by
  refine ⟨hq,hm,?_,?_⟩
  · intro j
    let e : X →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 j
    exact ((continuousOn_const.mul (e.continuous.comp_continuousOn hc)).add
      (e.continuous.comp_continuousOn hf)).congr (fun x hx => lap_velocity (hl x hx) j)
  intro y hy
  obtain ⟨R,hR,h⟩ := hr y hy
  exact ⟨R,hR,lap_velocity_deriv hy hl (hd y hy) h⟩

end FoldExit.Incoming
