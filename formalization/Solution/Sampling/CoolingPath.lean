module

public import Solution.Sampling.SpecificModel

@[expose] public section

/-! # One frozen path for every relative diffusion rate -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sampling
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation MeasureTheory
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family}
  {w w' v v' u u' y ξ η : X} {g : Chart} {z z' : Contact}
  {T S t s c b σ r δ d K L A C M E a ε : ℝ} {n j k : ℕ}
  {f f' U V Z : ℝ → X} {G : ℝ → X →L[ℝ] X} {D : LagBall ip}
  {ι : Type} {l : Filter ι}
open FoldExit.Sensitivity FoldExit.Correction
variable {W : Domain ip B m}
open FoldExit.Tails
open FoldExit.Homogeneous
variable {φ : Reaction} {h : State} {Y Z₁ Z₂ : ℝ → X}
variable {θ : ℝ} {I : Leakage.Branch} {H : Setup ip B m E b θ I}
open FoldExit.Curvature
variable {lam : Option ℝ} {x : Input}

def chilled (p : Model) (g : Chart) (a : ℝ) (w : X) :=
  Classical.epsilon (fun Y => frozen p 0 g (flat a) w Y)

structure Cooling (ip : IncomingParams p) (B : Box) (g : Chart) (a : ℝ) (w : X) : Prop where
  path : frozen p 0 g (flat a) w (chilled p g a w)
  bound : ∀ t ≥ 0, ‖chilled p g a w t‖ < ip.R_inc
  size : ‖w‖ < ip.R_inc
  rate : ∀ t ≥ 0, ‖chilled p g a w t - g.lower w‖ ≤ Real.exp (-Real.sqrt B.b*t)*(B.ρ/4)
  regular : ContinuousAt g.lower w

lemma lower_at_input (H : Setup ip B m E b θ I) (hx : x ∈ ball p B) :
    ContinuousAt (m.graph 0).lower (down p x.2) := by
  have hr := input_red H.H 0 hx
  have hon := hr.red.2.2.1 _ (left_mem_Icc.mpr hr.red.1.le)
  have hh := hr.red.2.2.2.2.1 _ (left_mem_Ico.mpr hr.red.1)
  rw [hr.red.2.1.1,proj_zero] at hon hh
  exact lower_continuous (H.H.charts 0) (by rw [H.H.graph]; exact hon)
    (by rw [H.H.graph]; exact hh)

lemma cooling (hl : 0 < p.L) (H : Setup ip B m E b θ I)
    (hv : (flat a,v) ∈ ball p B) : Cooling ip B (m.graph 0) a (down p v) := by
  obtain ⟨Z,hz,_,hr,hl₁⟩ := H.H.frozen_memory 0 hv
  obtain ⟨Y,hl₂,hb,_⟩ := (H.H.freeze 0 hv).limit
  have hw := (H.H.freeze 0 hv).hw
  simp only [down_flat H.hh,proj_zero] at hz hr hw
  have hf : frozen p 0 (m.graph 0) (flat a) (down p v) (chilled p (m.graph 0) a (down p v)) :=
    Classical.epsilon_spec (p:=fun Y => frozen p 0 (m.graph 0) (flat a) (down p v) Y) ⟨Z,hz⟩
  refine ⟨hf,?_,hw,?_,lower_at_input (x:=(flat a,v)) H hv⟩
  · intro t ht
    have h₁ := (hl₁ t ht).tendsto_at (right_mem_Icc.mpr ht)
    have h₂ := (hl₂ t ht).tendsto_at (right_mem_Icc.mpr ht)
    rw [frozen_unique hl hf hz t ht,tendsto_nhds_unique h₁ h₂]
    exact hb t ht
  intro t ht
  rw [frozen_unique hl hf hz t ht]
  exact hr t ht

lemma Cooling.start (h : Cooling ip B g a w) : chilled p g a w 0 = flat a :=
  h.path.1.1.trans (proj_zero _)

lemma Cooling.continuous (h : Cooling ip B g a w) :
    ContinuousOn (chilled p g a w) (Ici 0) := h.path.1.2.1

lemma Cooling.bound_on (h : Cooling ip B g a w) (ht : 0 < t) (hs : 0 ≤ s) :
    ‖Real.exp (-2*s) • chilled p g a w (s/t)‖ ≤ Real.exp (-2*s) * ip.R_inc := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (h.bound _ (div_nonneg hs ht.le)).le (Real.exp_pos _).le

lemma exp_envelope (M : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-2*x)*M) (Ici 0) := by
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-2*x)) (Ici 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  exact hi.mul_const M

lemma Cooling.integrable (h : Cooling ip B g a w) (ht : 0 < t) :
    IntegrableOn (fun x => Real.exp (-2*x) • chilled p g a w (x/t)) (Ici 0) := by
  have hc : ContinuousOn (fun x => Real.exp (-2*x) • chilled p g a w (x/t)) (Ici 0) :=
    (by fun_prop : ContinuousOn (fun x : ℝ => Real.exp (-2*x)) (Ici 0)).smul
      (h.continuous.comp (f:=fun x => x/t) (by fun_prop)
        (fun _ hx => div_nonneg hx ht.le))
  exact (exp_envelope ip.R_inc).mono' (hc.aestronglyMeasurable measurableSet_Ici)
    ((ae_restrict_mem measurableSet_Ici).mono fun _ hx => h.bound_on ht hx)

def signal (hl : 0 < p.L) (g : Chart) (a : ℝ) (w : X) (lam : Option ℝ) :=
  mix hl 1 (sample g w a (chilled p g a w) lam)

theorem Cooling.respond (hl : 0 < p.L) (h : Cooling ip B g a w) :
    response p g w a (signal hl g a w) :=
  ⟨⟨chilled p g a w,h.path,fun _ ht => h.integrable ht,fun _ _ => mixed_coordinates hl _⟩,
    mix_flat_coef hl one_pos a⟩

end FoldExit.Sampling
