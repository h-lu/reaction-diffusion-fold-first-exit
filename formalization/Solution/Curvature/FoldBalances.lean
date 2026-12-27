module

public import Solution.Curvature.ProfileRegularity

public section

/-! # Three identities on the critical equilibrium family -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Curvature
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

lemma profile_lap (W : Domain ip B m) (hv : ‖QCLM v‖ < (graph ip).Z) :
    lap p (fastProfile ip v) (-F p 0 0 (fastProfile ip v) (slowProfile ip v)) := by
  obtain ⟨hi,hs,_⟩ := profile_data W hv
  have hl := hi.2.2.2.2.2
  unfold speed at hs
  rw [hs,zero_smul,zero_sub] at hl
  exact hl

lemma at_critical (hl : 0 < p.L) (hi : invariantAt p 0 g a v)
    (hd : deriv (fun s => speed p 0 g s v) a = 0) :
    avg (forceD p (g.U a v) v (fderiv ℝ (surface g) (a,v) (1,0)) 0) = 0 := by
  have h : DifferentiableAt ℝ (surface g) (a,v) := hi.2.2.2.2.1.differentiableAt (by norm_num)
  have hu := h.hasFDerivAt.comp_hasDerivAt (l:=surface g) a
    ((hasDerivAt_id' a).prodMk (hasDerivAt_const a v))
  have he := forceD_chain hl (U:=fun s => g.U s v) (V:=fun _ => v) hi.2.2.2.1 hu
    (hasDerivAt_const a v)
  exact (avgCLM.hasFDerivAt.comp_hasDerivAt a he).deriv.symm.trans hd

lemma null_balance (W : Domain ip B m) (hv : ‖QCLM v‖ < (graph ip).Z) :
    avg (forceD p (fastProfile ip v) (slowProfile ip v) (nullProfile ip v) 0) = 0 := by
  obtain ⟨hi,_,hd⟩ := profile_data W hv
  exact at_critical ip.rp.fc.fb.hL hi hd

lemma ray {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → E}
    (hf : DifferentiableAt ℝ F v) (y : X) :
    HasDerivAt (fun t : ℝ => F (v+t • y)) (fderiv ℝ F v y) 0 := by
  have hv : HasDerivAt (fun t : ℝ => v+t • y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add v
  have hd : DifferentiableAt ℝ F (v+(0:ℝ) • y) := by simpa using hf
  simpa only [zero_smul,add_zero,Function.comp_def] using! hd.hasFDerivAt.comp_hasDerivAt 0 hv

lemma zero_ray {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → E}
    (hf : DifferentiableAt ℝ F 0) (y : X) :
    HasDerivAt (fun t : ℝ => F (t • y)) (fderiv ℝ F 0 y) 0 := by
  simpa only [zero_add] using ray hf y

lemma tangent_balance (W : Domain ip B m) (y : X) :
    ∀ᶠ v in 𝓝 (0:X), avg (forceD p (fastProfile ip v) (slowProfile ip v)
      (fderiv ℝ (fastProfile ip) v y) (fderiv ℝ (slowProfile ip) v y)) = 0 := by
  filter_upwards [(near_projection ip).eventually_nhds,
    (fast_regular W).eventually (by simp),(slow_regular ip).eventually (by simp)]
    with v hv hu hs
  have ht : Tendsto (fun t : ℝ => v+t • y) (𝓝 0) (𝓝 v) := by
    simpa using (show Continuous (fun t : ℝ => v+t • y) by fun_prop).tendsto 0
  have hi := (profile_data W hv.self_of_nhds).1
  have hf := forceD_chain ip.rp.fc.fb.hL (t:=0)
    (U:=fun t : ℝ => fastProfile ip (v+t • y)) (V:=fun t : ℝ => slowProfile ip (v+t • y))
    (by simp only [zero_smul,add_zero]; exact hi.2.2.2.1)
    (ray (hu.differentiableAt (by norm_num)) y) (ray (hs.differentiableAt (by norm_num)) y)
  have hh := avgCLM.hasFDerivAt.comp_hasDerivAt 0 hf
  simp only [zero_smul,add_zero] at hh
  exact hh.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    ((ht.eventually hv).mono fun _ hx => (profile_data W hx).2.1))

end FoldExit.Curvature
