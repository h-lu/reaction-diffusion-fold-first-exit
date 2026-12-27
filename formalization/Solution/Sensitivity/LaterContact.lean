module

public import Solution.Sensitivity.DriftIncrement

@[expose] public section

/-! # One-sided correction when the new contact occurs later -/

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

lemma Member.late_force (hw : Member W w) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 w, Member W u → ∀ s ∈ Ioo (orbit m w).T (orbit m u).T,
      ‖heat p ((orbit m u).T-s) ((orbit m w).V-reaction ip (orbit m w).v+
        reaction ip ((orbit m u).path s))-(orbit m w).V‖ ≤ ε := by
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_heat p (orbit m w).V 0 (show (0:ℝ) ≤ 0 from le_rfl)) (ε/2) (half_pos he)
  have hp := slow_H_pos ip.rp
  have hq := div_pos (half_pos he) hp
  filter_upwards [small_cost w (timeCost ip) hδ,
    small_cost w (W.M*timeCost ip+terminalCost ip W.M) (pow_pos hq 2)] with u ht hr hu s hs
  have h₀ := sub_nonneg.mpr hs.2.le
  have h₁ : ‖heat p ((orbit m u).T-s) (orbit m w).V-(orbit m w).V‖ ≤ ε/2 := by
    have hd := (sub_le_sub_left hs.1.le (orbit m u).T).trans
      ((le_abs_self _).trans (time_bound hu hw))
    have hx := hh (show (orbit m u).T-s ∈ Ici 0 from h₀)
      (by rw [Real.dist_eq,sub_zero,abs_of_nonneg h₀]; exact hd.trans_lt ht)
    rw [dist_eq_norm,heat_zero] at hx
    exact hx.le
  have h₂ := hu.reaction_holder hw (s:=s) ⟨hw.time.1.le.trans hs.1.le,hs.2.le⟩
  have h₃ := (hu.last_segment hw (Ioo_subset_Icc_self hs)).trans hr.le
  have h₄ := h₂.trans ((le_div_iff₀' hp).mp (Real.sqrt_le_iff.mpr ⟨hq.le,h₃⟩))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (heat p ((orbit m u).T-s) (orbit m w).V) _).trans
    ((add_le_add ((heat_difference p h₀ _ _).trans ?_) h₁).trans (add_halves ε).le)
  rw [show (orbit m w).V-reaction ip (orbit m w).v+reaction ip ((orbit m u).path s)-
      (orbit m w).V = reaction ip ((orbit m u).path s)-reaction ip (orbit m w).v by abel]
  exact h₄

def drift (p : Model) (m : Family) (u w : X) :=
  (orbit m u).v-(orbit m w).v-shiftJump p m u w-
    ((orbit m u).T-(orbit m w).T) • (orbit m w).V

lemma Member.late_drift (hw : Member W w) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 w, Member W u → (orbit m w).T ≤ (orbit m u).T →
      ‖drift p m u w‖ ≤ ε*|(orbit m u).T-(orbit m w).T| := by
  filter_upwards [hw.late_force he] with u hf hu hs
  have hm := mild_restrict_right zero_le_one hw.time.1.le hs hu.equation
  have hc := hu.window.slow_continuous.mono (Icc_subset_Icc_left hw.time.1.le)
  rw [abs_of_nonneg (sub_nonneg.mpr hs),drift,shiftJump,common,min_eq_right hs]
  exact transported_increment hs hm hc hw.red.2.2.2.2.2.2.1 (hf hu)

end FoldExit.Sensitivity
