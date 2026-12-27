module

public import Solution.Sensitivity.LaterContact

public section

/-! # First variation including the velocity times the change in contact time -/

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

lemma Member.early_drift (hw : Member W w) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 w, Member W u → (orbit m u).T ≤ (orbit m w).T →
      ‖drift p m u w‖ ≤ ε*|(orbit m u).T-(orbit m w).T| := by
  have hd := hw.red.2.2.2.2.2.2.2.isLittleO.bound he
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhdsWithin_iff.mp hd
  filter_upwards [small_cost w (timeCost ip) hδ] with u hf hu hs
  have h₀ := hh (a:=(orbit m u).T) ⟨by
    rw [Metric.mem_ball,Real.dist_eq]
    exact (time_bound hu hw).trans_lt hf,hs⟩
  simp only [mem_ofPred_eq,Real.norm_eq_abs] at h₀
  rw [drift,shiftJump,common,min_eq_left hs,sub_self,heat_zero,jump,Contact.v,Contact.v]
  rw [show (orbit m u).path (orbit m u).T-(orbit m w).path (orbit m w).T-
    ((orbit m u).path (orbit m u).T-(orbit m w).path (orbit m u).T) =
    (orbit m w).path (orbit m u).T-(orbit m w).path (orbit m w).T by abel]
  exact h₀

theorem Member.moving_tangent (hw : Member W w) (P : Linearized W w) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 w, Member W u →
      ‖(orbit m u).v-(orbit m w).v-(P.final (u-w)+
        ((orbit m u).T-(orbit m w).T) • (orbit m w).V)‖ ≤ ε*‖u-w‖ := by
  have hp := timeCost_pos ip
  have hd := div_pos (half_pos he) hp
  filter_upwards [hw.early_drift hd,hw.late_drift hd,hw.shifted_tangent P (half_pos he)]
    with u h₁ h₂ h₃ hu
  have hh := (le_total (orbit m u).T (orbit m w).T).elim (h₁ hu) (h₂ hu)
  have hg := hh.trans (mul_le_mul_of_nonneg_left (time_bound hu hw) hd.le)
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hg
  rw [show (orbit m u).v-(orbit m w).v-(P.final (u-w)+
    ((orbit m u).T-(orbit m w).T) • (orbit m w).V) =
    drift p m u w+(shiftJump p m u w-P.final (u-w)) by unfold drift; abel]
  exact (norm_add_le _ _).trans ((add_le_add hg (h₃ hu)).trans_eq (by ring))

end FoldExit.Sensitivity
