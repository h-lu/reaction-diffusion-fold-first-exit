module

public import Solution.Sensitivity.VaryGenerator

public section

/-! # Stability of the fixed-time evolution in operator norm -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Sensitivity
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
variable {W : Domain ip B m}

lemma Member.fixed_operator (hw : Member W w) (P : Linearized W w)
    (hs : s ∈ Ico 0 (orbit m w).T) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 w, Member W u → ∀ R : Linearized W u, ∀ y,
      ‖R.path y s-P.path y s‖ ≤ ε*‖y‖ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (P.coeff.cont.mono (initial_segment hs))
  let L := max 1 C
  have hL : 0 < L := lt_max_of_lt_left one_pos
  have hd := div_pos he (Real.exp_pos (L*s))
  have hg := growth_pos (2*W.op.linear)
  have hδ := div_pos hd hg
  filter_upwards [hw.compact_operator hs hδ,before_contact hw hs.2] with u hr ht hu R y
  have hs' : s ∈ Ico 0 (orbit m u).T := ⟨hs.1,(ht hu).trans_le (min_le_left _ _)⟩
  have ha := mul_nonneg hd.le (norm_nonneg y)
  have H := mild_stability hs.1 hL ha
    (mild_mono (R.solution y) (initial_segment hs'))
    (mild_mono (P.solution y) (initial_segment hs))
  refine (H ?_ s (right_mem_Icc.mpr hs.1)).trans ?_
  · intro x hx
    have h := operator_split _ _ _ (P.path y x) (hr hu x hx) ((hC x hx).trans (le_max_right 1 _))
      (R.stable y (initial_segment hs' hx)) hδ.le
    rwa [← mul_assoc,div_mul_cancel₀ _ hg.ne'] at h
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ha
    (hs.2.le.trans hw.time.2)) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (Real.exp_pos _).ne']

end FoldExit.Sensitivity
