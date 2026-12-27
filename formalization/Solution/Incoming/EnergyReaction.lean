module

public import Solution.Incoming.EntrySlope
public import Solution.Incoming.EnergyNorm

@[expose] public section

/-! # Spatial estimates for the reactions on the entrance layer -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE

variable {p : Model} {a b δ γ L : ℝ} {u z v w : X} {ip : IncomingParams p} {n : ℕ}

structure NearField (ip : IncomingParams p) (a δ : ℝ) (u : X) : Prop where
  small : ‖u‖ < ip.R_inc
  close : ∀ x ∈ domK p, |value p u x - a| < δ

lemma nearField_radius (ip : IncomingParams p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d > (0:ℝ), ∀ (a : ℝ) (u : X), ‖u‖ < ip.R_inc → ‖u - flat a‖ ≤ d → NearField ip a δ u := by
  let K := Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨δ/(K+1),by positivity,?_⟩
  intro a u hu hd
  refine ⟨hu,?_⟩
  intro x _
  have h := value_abs_le ip.rp.fc.fb.hL (u-flat a) x
  rw [value_sub' ip.rp.fc.fb.hL,Spectral.value_flat] at h
  refine h.trans_lt ((mul_le_mul_of_nonneg_left hd hK).trans_lt ?_)
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith only [hδ]

private def reactionField (p : Model) (f : Reaction) (u v : X) :=
  bundle (pointwise p f 0 u v)

private lemma value_fast (hL : 0 < p.L) (hs : safe p 0 u v) {x : ℝ} (hx : x ∈ domK p) :
    value p (reactionField p p.f u v) x = p.f (value p u x,value p v x,0) := by
  have hc : ContinuousOn (fun y => p.f (value p u y,value p v y,0)) (domK p) :=
    fun y hy => (ContinuousAt.comp (g := p.f) (f := fun s => (value p u s,value p v s,0))
      (contDiffAt_f_reaction (hs.1 y hy).1).continuousAt
      ((continuous_value hL u).continuousAt.prodMk
        ((continuous_value hL v).continuousAt.prodMk continuousAt_const))).continuousWithinAt
  exact value_analysis_eq hL hc hs.2.1 x hx

private lemma value_slow (hL : 0 < p.L) (hs : safe p 0 u v) {x : ℝ} (hx : x ∈ domK p) :
    value p (reactionField p p.g u v) x = p.g (value p u x,value p v x,0) := by
  have hc : ContinuousOn (fun y => p.g (value p u y,value p v y,0)) (domK p) :=
    fun y hy => (ContinuousAt.comp (g := p.g) (f := fun s => (value p u s,value p v s,0))
      (hs.1 y hy).2.continuousAt
      ((continuous_value hL u).continuousAt.prodMk
        ((continuous_value hL v).continuousAt.prodMk continuousAt_const))).continuousWithinAt
  exact value_analysis_eq hL hc hs.2.2 x hx

lemma NearField.safe (hu : NearField ip a δ u) (hv : NearField ip b δ v) :
    safe p 0 u v :=
  ip.hsafe_ball 0 ⟨le_rfl,ip.he_safe_pos.le⟩ u v hu.small hv.small

lemma ScalarDamping.shift_field (h : ScalarDamping p a b δ γ L)
    (hu : NearField ip a δ u) (hz : NearField ip a δ z) (hv : NearField ip b δ v)
    (hp : proj n u = u) (hq : proj n z = z) :
    spatial p 0 (F p n 0 u v - F p n 0 z v - (-γ) • (u-z)) ≤
      γ/2 * spatial p 0 (u-z) := by
  let R := reactionField p p.f
  have he : F p n 0 u v - F p n 0 z v - (-γ) • (u-z) =
      proj n (R u v - R z v - (-γ) • (u-z)) := by
    rw [← projCLM_eq_proj,map_sub,map_sub,map_smul,map_sub]
    simp only [projCLM_eq_proj,hp,hq]
    rfl
  rw [he]
  refine (energy_project _ _ _).trans (energy_domination ip.rp.fc.fb.hL (half_pos h.decay).le ?_)
  intro x hx
  have hL := ip.rp.fc.fb.hL
  rw [value_sub' hL,value_sub' hL,value_smul,value_sub' hL,
    value_fast hL (hu.safe hv) hx,value_fast hL (hz.safe hv) hx]
  exact h.shift _ _ _ (hu.close x hx) (hz.close x hx) (hv.close x hx)

lemma ScalarDamping.fast_slow (h : ScalarDamping p a b δ γ L) (n : ℕ)
    (hz : NearField ip a δ z) (hv : NearField ip b δ v) (hw : NearField ip b δ w) :
    spatial p 0 (F p n 0 z v - F p n 0 z w) ≤ L * spatial p 0 (v-w) := by
  have hL := ip.rp.fc.fb.hL
  rw [F,F,← projCLM_eq_proj,← projCLM_eq_proj,← map_sub,projCLM_eq_proj]
  refine (energy_project _ _ _).trans (energy_domination hL h.bound ?_)
  intro x hx
  rw [value_sub' hL,value_sub' hL]
  exact (show |value p (reactionField p p.f z v) x - value p (reactionField p p.f z w) x| ≤
      L * |value p v x - value p w x| by
    rw [value_fast hL (hz.safe hv) hx,value_fast hL (hz.safe hw) hx]
    exact h.fast _ _ _ (hz.close x hx) (hv.close x hx) (hw.close x hx))

private lemma slow_field_project (p : Model) (n : ℕ) (u v z w : X) :
    spatial p 0 (G p n 0 u v - G p n 0 z w) ≤
      spatial p 0 (reactionField p p.g u v - reactionField p p.g z w) := by
  rw [G,G,add_sub_add_left_eq_sub,← projCLM_eq_proj,← projCLM_eq_proj,← map_sub,projCLM_eq_proj,
    ← QCLM_eq_Q,← QCLM_eq_Q,← map_sub,QCLM_eq_Q]
  exact (energy_project p n _).trans (energy_Q p _)

lemma ScalarDamping.slow_both (h : ScalarDamping p a b δ γ L) (n : ℕ)
    (hu : NearField ip a δ u) (hz : NearField ip a δ z) (hv : NearField ip b δ v)
    (hw : NearField ip b δ w) :
    spatial p 0 (G p n 0 u v - G p n 0 z w) ≤ L * (spatial p 0 (u-z) + spatial p 0 (v-w)) := by
  have hL := ip.rp.fc.fb.hL
  rw [mul_add]
  refine (energy_dist p _ (G p n 0 z v) _).trans (add_le_add ?_ ?_)
  · refine (slow_field_project _ _ _ _ _ _).trans (energy_domination hL h.bound ?_)
    intro x hx
    rw [value_sub' hL,value_sub' hL,value_slow hL (hu.safe hv) hx,value_slow hL (hz.safe hv) hx]
    simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (_ : ℝ))] using
      h.slow _ _ _ _ (hu.close x hx) (hz.close x hx) (hv.close x hx) (hv.close x hx)
  · refine (slow_field_project _ _ _ _ _ _).trans (energy_domination hL h.bound ?_)
    intro x hx
    rw [value_sub' hL,value_sub' hL,value_slow hL (hz.safe hv) hx,value_slow hL (hz.safe hw) hx]
    simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (_ : ℝ))] using
      h.slow _ _ _ _ (hz.close x hx) (hz.close x hx) (hv.close x hx) (hw.close x hx)

end FoldExit.Incoming
