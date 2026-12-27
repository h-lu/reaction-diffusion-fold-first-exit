module

public import Solution.Observation.Separated
public import Solution.Incoming.EnergyNorm

@[expose] public section

/-! # Continuity and pointwise lower bounds for simultaneous observations -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Observation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {B : Box} {n k j d : ℕ} {m : Family} {r r' : Run} {x y : Input}
    {u v w : X} {a b c C e E s t δ R : ℝ} {o : Obs}

lemma spatial_continuous (p : Model) (j : ℕ) : Continuous (spatial p j) := by
  by_cases hj : j = 0
  · subst j
    exact (show spatial p 0 = fun v => ‖coefficients p v‖ from
      funext fun v => (coefficients_norm p v).symm) ▸ (coefficients p).continuous.norm
  rw [show spatial p j = fun v => ‖v‖ by funext v; simp [spatial,hj]]
  exact continuous_norm

lemma spatial_nonneg (p : Model) (j : ℕ) (u : X) : 0 ≤ spatial p j u := by
  unfold spatial
  split <;> positivity

lemma spatial_mean (p : Model) (j : ℕ) (u : X) : |avg u| ≤ spatial p j u := by
  by_cases hj : j = 0
  · subst j
    rw [← coefficients_norm]
    have h : avg (coefficients p u) = avg u := by simp [avg,coefficients_apply,coef,q_zero]
    exact h ▸ mean_le (coefficients p u)
  simpa only [spatial,hj,↓reduceIte] using mean_le u

def together (p : Model) (j : ℕ) (r r' : Run) (t : ℝ) :=
  spatial p j (r.u t-r'.u t)+spatial p j (r.v t-r'.v t)

lemma path_continuous (h : first p B n e x r) (ht : t ≤ r.t) :
    ContinuousOn r.u (Icc 0 t) ∧ ContinuousOn r.v (Icc 0 t) := by
  obtain ⟨_,_,_,T,hT,_,hu,hv⟩ := h
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right (ht.trans hT.le)
  exact ⟨hu.2.1.mono hsub,hv.2.1.mono hsub⟩

lemma sync_bound (h : realizes p B m E) (hx : x ∈ ball p B) (he : e ∈ Ioo 0 E)
    (ht : t ∈ Icc 0 (min (m.run n e x).t (m.run 0 e x).t)) (j : ℕ) :
    together p j (m.run n e x) (m.run 0 e x) t ≤ sync p n m j e x := by
  let r := m.run n e x
  let r' := m.run 0 e x
  have h₁ := path_continuous (realized h hx he n) (min_le_left r.t r'.t)
  have h₂ := path_continuous (realized h hx he 0) (min_le_right r.t r'.t)
  have hc : ContinuousOn (together p j r r') (Icc 0 (min r.t r'.t)) :=
    ((spatial_continuous p j).comp_continuousOn (h₁.1.sub h₂.1)).add
      ((spatial_continuous p j).comp_continuousOn (h₁.2.sub h₂.2))
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove (mem_image_of_mem _ ht)

lemma sync_initial (h : realizes p B m E) (hx : x ∈ ball p B) (he : e ∈ Ioo 0 E) (n j : ℕ) :
    spatial p j (proj n (down p x.1)-down p x.1) ≤ sync p n m j e x := by
  have h₁ := realized h hx he n
  have h₂ := realized h hx he 0
  have hb := sync_bound h hx he (n:=n) (left_mem_Icc.mpr (le_min h₁.1.le h₂.1.le)) j
  obtain ⟨_,_,_,_,_,_,hu,_⟩ := h₁
  obtain ⟨_,_,_,_,_,_,hv,_⟩ := h₂
  rw [together,hu.1,hv.1,proj_zero] at hb
  exact (le_add_of_nonneg_right (spatial_nonneg _ _ _)).trans hb

end FoldExit.Observation
