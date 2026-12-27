module

public import Solution.Wave.EnergyReaction

@[expose] public section

/-! # Locality of the pointwise bounds through the stopping time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wave
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate MeasureTheory
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t s T C c K E : ℝ} {n k : ℕ} {x y : Input} {m : Family} {z z' : Contact}
    {r r' : Run} {v w : X} {u u' f g : ℝ → X} {d : ℝ → ℝ}
variable {R L M a b δ α l σ : ℝ} {u₀ v₀ : X}

open FoldExit.Inner

structure WorkingWindow (ip : IncomingParams p) (R M : ℝ) : Prop where
  scalar : ScalarWindow p R M
  includeFields : ∀ u : X, ‖u‖ < ip.R_inc → |avg u| < R ∧ ∀ x : ℝ, |value p u x| < R

lemma WorkingWindow.range (W : WorkingWindow ip R M) (h : Entry S J q₀ n e x z r)
    (he : e < R) (ht : t ∈ Icc 0 r.t) : Range p (r.u t) (r.v t) e R := by
  obtain ⟨hu,hv⟩ := Accuracy.inside h ht
  obtain ⟨hf,hf'⟩ := W.includeFields _ hu
  obtain ⟨hg,hg'⟩ := W.includeFields _ hv
  have h₀ : |e| < R := by rwa [abs_of_pos h.he.1]
  constructor
  · simpa only [meanState,Prod.norm_def,Real.norm_eq_abs] using max_lt hf (max_lt hg h₀)
  intro y _
  simpa only [pointState,Prod.norm_def,Real.norm_eq_abs] using max_lt (hf' y) (max_lt (hg' y) h₀)

lemma spatial_restrict (H : SpatialWindow ip) (hr : 0 < R) (hR : R ≤ ip.R_inc) :
    Nonempty (SpatialWindow (ip.withRadius hr hR)) := by
  refine ⟨⟨H.E,H.C,H.K,H.hE,H.hC,H.hK,?_,?_⟩⟩
  · intro n e u v A B he hu hv
    exact H.slow n e u v A B he (hu.trans_le hR) (hv.trans_le hR)
  intro n e t a u v he ht hm hc hb
  exact H.fast he ht hm hc fun s hs => ⟨(hb s hs).1.trans_le hR,(hb s hs).2.trans_le hR⟩

lemma select_radius (ip : IncomingParams p) (h : ScalarWindow p R M) :
    ∃ r > (0:ℝ), ∃ hr : r ≤ ip.R_inc, ∀ h' : 0 < r, WorkingWindow (ip.withRadius h' hr) R M := by
  let C := Real.sqrt 2 * Real.sqrt (∑' j : ℕ, (q p j)⁻¹)
  have hC : 0 < 1+C := by dsimp [C]; positivity
  let r := min (R/(1+C)) ip.R_inc
  have hr : 0 < r := lt_min (div_pos h.pos hC) ip.hR_inc_pos
  refine ⟨r,hr,min_le_right _ _,fun h' => ⟨h,?_⟩⟩
  intro u hu
  have hs := (lt_div_iff₀' hC).mp (show ‖u‖ < R/(1+C) from hu.trans_le (min_le_left _ _))
  have hc : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨(mean_le _).trans_lt ?_,fun x => (value_abs_le ip.rp.fc.fb.hL u x).trans_lt ?_⟩
  · linarith only [hs,mul_nonneg hc (norm_nonneg u)]
  change C * ‖u‖ < R
  linarith only [hs,norm_nonneg u]

theorem working_window (ha : admissible p) :
    ∃ ip : IncomingParams p, ∃ _ : OperatorWindow ip, ∃ _ : SpatialWindow ip,
      ∃ R M, WorkingWindow ip R M ∧ small p fun B E => ∃ m, Nonempty (PassageBox ip B m E) := by
  obtain ⟨ip,⟨A⟩,⟨H⟩,l,hl,h⟩ := spatial_window ha
  obtain ⟨R,M,hc⟩ := scalar_window ha
  obtain ⟨s,hs,hs',hw⟩ := select_radius ip hc
  obtain ⟨H'⟩ := spatial_restrict H hs hs'
  refine ⟨ip.withRadius hs hs',A.restrict hs hs',H',R,M,hw hs,passage_box_at ha _ ⟨l,hl,?_⟩⟩
  intro b hb
  obtain ⟨K,u⟩ := h b hb
  exact ⟨K,uniform_restrict u hs hs'⟩

end FoldExit.Wave
