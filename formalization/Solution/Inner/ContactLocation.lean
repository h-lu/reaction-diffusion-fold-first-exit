module

public import Solution.Inner.FoldGap
public import Solution.Incoming.ContactInverse

public section

/-! # Location of the double zero and the remaining slow-time interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ}
    {E C M : ℝ} {x : Input} {z : Contact} {v w : X}

lemma contact_point (H : LayerBox ip B m E) (hh : 1 ≤ p.h) (n : ℕ)
    (hx : x ∈ ball p B) :
    let z := contact p n m x
    let g := buildChart ip.rp.fc n
    FoldPoint ip.rp.fc n z ∧ |critical g z| ≤ B.ρ/4 := by
  intro z g
  obtain ⟨d,hd,h⟩ := H.window.reducedData
  obtain ⟨_,hs⟩ := h n _ ((avg_down hh x.2).trans hx.1)
    ((down_distance hh x.2 B.b).trans_lt (hx.2.2.trans_lt hd))
  rw [H.window.graph] at hs
  have ht := H.window.entry n x hx (E/2) ⟨half_pos H.window.hE,half_lt_self H.window.hE⟩
  have h₁ := right_mem_Icc.mpr ht.red.red.1.le
  have hv : onLower p n g z.v := ht.red.red.2.2.1 _ h₁
  have h₀ : speed p n g (critical g z) z.v = 0 := by
    rw [← show g.low z.v = critical g z from ht.red.contact_low]
    exact hv.2.2.1
  refine ⟨⟨domain_iff.mpr ht.red.contact_domain,h₀,hs.2.2.2.1,ht.tube.k⟩,?_⟩
  have hf := chart_fold_norm_le ip.rp.fc n hv.1.2.2
  rw [← ip.rp.hC_f_eq] at hf
  have hp : 0 ≤ ip.rp.C_f := by
    rw [ip.rp.hC_f_eq]
    have := ip.rp.fc.fb.hC_a0_pos
    have := ip.rp.fc.fb.hC_z_pos
    positivity
  exact hf.trans ((mul_le_mul_of_nonneg_left (ht.red.fluct _ h₁).le hp).trans ht.hq)

lemma time_gap (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (hr : reduced p n (buildChart ip.rp.fc n) z w) (hw : avg w = B.b)
    (hf : ‖Q z.v‖ ≤ B.b/(8*(1+2*ip.rp.fc.fb.C_z))) :
    z.T ≤ 9*B.b/8 := by
  let g := buildChart ip.rp.fc n
  have ht := right_mem_Icc.mpr hr.1.le
  have hv : onLower p n g z.v := hr.2.2.1 _ ht
  have h₁ := hgt_min_lipschitz ip.rp.fc n hv.1.2.2
    (show ‖(0:X)‖ < ip.rp.fc.Z_c by rw [norm_zero]; exact ip.rp.fc.hZ_pos)
  rw [hc.2.2.2.1,hc.2.2.2.2.1,sub_zero,sub_zero] at h₁
  have h₂ : avg z.v = B.b-z.T := (reduced_avg hr ht).trans (congrArg (· - z.T) hw)
  have h₃ : avg z.v = g.hgt (g.fold (Q z.v)) (Q z.v) := sub_eq_zero.mp hr.2.2.2.2.2.1
  have h₄ := (le_div_iff₀ (by have := ip.rp.fc.fb.hC_z_pos; positivity)).mp hf
  change |g.hgt (g.fold (Q z.v)) (Q z.v)| ≤ _ at h₁
  rw [← h₃,h₂] at h₁
  linarith only [(abs_le.mp h₁).1,h₄,norm_nonneg (Q z.v)]

end FoldExit.Inner
