module

public import Solution.Outgoing.StableIntegral

@[expose] public section

/-! # Linearity and terminal estimates for the homogeneous propagator -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Outgoing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming MeasureTheory
variable {p : Model} {n : ℕ} {A : ℝ → X →L[ℝ] X} {s t T C l d a b K : ℝ} {u v w : X}
    {y z f g F : ℝ → X} {Y Z : ℝ → ℝ → X}

def Evolves (p : Model) (n : ℕ) (A : ℝ → X →L[ℝ] X) (s : ℝ) (u : X) (y : ℝ → X) :=
  mild p n 1 s (Icc s 0) u (fun x => A x (y x)) y

lemma Evolves.cont (h : Evolves p n A s u y) : ContinuousOn y (Icc s 0) := h.2.1
lemma Evolves.initial (h : Evolves p n A s u y) : y s = u := h.1

lemma Evolves.mode (h : Evolves p n A s u y) (H : StableFlow p n A)
    (ht : t ∈ Ioo s 0) (j : ℕ) :
    HasDerivAt (fun r => y r j) (-μ p j * y t j + A t (y t) j) t :=
  hasDerivAt_coord_mild h ((H.continuous.mono Icc_subset_Iic_self).clm_apply h.cont) ht j

lemma Evolves.scale (h : Evolves p n A s u y) (H : StableFlow p n A) (hs : s ≤ 0) (c : ℝ) :
    Evolves p n A s (c • u) (fun x => c • y x) := by
  rw [← h.initial]
  have hc : ContinuousOn (fun x => c • y x) (Icc s 0) := h.cont.const_smul c
  unfold Evolves
  refine mild_of_hasDerivAt_lap (p := p) (n := n) hs hc ((H.continuous.mono Icc_subset_Iic_self).clm_apply hc) ?_ ?_
  · intro t ht
    rw [← projCLM_eq_proj,map_smul,projCLM_eq_proj,(h.2.2 _ ht).1]
  intro t ht j
  simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  exact ((h.mode H ht j).const_mul c).congr_deriv (by ring)

lemma Evolves.restrict (h : Evolves p n A s u y) (ht : t ∈ Icc s 0) :
    Evolves p n A t (y t) y := mild_restrict_right zero_le_one ht.1 ht.2 h

lemma StableFlow.terminal_step (H : StableFlow p n A) (ht : t ∈ Icc s 0)
    (hu : Evolves p n A t u f) (hy : Evolves p n A s v y) (hz : Evolves p n A s w z)
    (h₁ : avg u = 0) (h₂ : avg v = 0) (h₃ : avg w = 0) :
    ‖f 0-y 0-(t-s) • z 0‖ ≤ Real.exp (μ p 1/2*t)*‖u-y t-(t-s) • z t‖ := by
  have h₄ := H.difference ht.2 hu (hy.restrict ht)
  have h₅ := H.difference ht.2 h₄ ((hz.restrict ht).scale H ht.2 (t-s))
  have hm : avg (u-y t-(t-s) • z t) = 0 := by
    change avg u-avg (y t)-(t-s)*avg (z t) = 0
    rw [h₁,H.average h₂ hy ht,H.average h₃ hz ht]
    ring
  have hb := H.decay hm h₅ (right_mem_Icc.mpr ht.2)
  rwa [zero_sub,neg_mul_neg] at hb

end FoldExit.Outgoing
