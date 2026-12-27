module

public import Solution.Stationary.StationaryRegularity

@[expose] public section

/-! # Lifting a prescribed slow background to an interior stationary pair -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Stationary

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Separation FoldExit.Curvature
variable {ι : Type} {l : Filter ι} {xs : ι → Input}

def liftEntry (p : Model) (u : X) :=
  bundle fun j => q p j ^ (((p.h:ℝ)-1)/2) * u j

lemma lift_entry (hh : 1 ≤ p.h) (hu : Sob p (p.h-1) u C) :
    down p (liftEntry p u) = u ∧ ‖liftEntry p u‖ ≤ C := by
  let c := fun j => q p j ^ (((p.h:ℝ)-1)/2) * u j
  have he (j : ℕ) : q p j ^ (p.h-1) * u j ^ 2 = c j ^ 2 := by
    unfold c
    rw [mul_pow,← Real.rpow_mul_natCast (q_pos p j).le,
      show ((↑p.h-1:ℝ)/2)*(↑(2:ℕ):ℝ) = ↑(p.h-1:ℕ) by rw [Nat.cast_sub hh]; push_cast; ring,
      Real.rpow_natCast]
  have hm : Memℓp c 2 := by
    rw [memℓp_two_iff_summable]
    exact hu.summable.congr he
  have hv (j : ℕ) : liftEntry p u j = c j := bundle_apply_of_mem hm j
  constructor
  · rw [← downCLM_eq_down hh]
    ext j
    rw [downCLM,diagCLM_apply,hv]
    exact inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (q_pos p j) _).ne' _
  apply le_of_sq_le_sq _ hu.nn
  rw [norm_sq_eq_tsum]
  exact (tsum_congr (fun j => by rw [hv,he])).trans_le hu.total

def prepare (p : Model) (B : Box) (m : Family) (x : Input) : Input :=
  (flat (center p B.b) + liftEntry p (rest p m x - flat (center p B.b)), x.2)

lemma prepare_limit (J : Upper.Context h) (hx : ∀ᶠ i in l, xs i ∈ ball p B)
    (hy : Tendsto (fun i => (xs i).2) l (𝓝 (flat B.b))) :
    Tendsto (fun i => prepare p B m (xs i)) l (𝓝 (centerPair p B)) ∧
    ∀ᶠ i in l, fixed p m (prepare p B m (xs i)) := by
  constructor
  · change Tendsto (fun i => ((prepare p B m (xs i)).1, (xs i).2)) l
      (𝓝 (flat (center p B.b),flat B.b))
    refine Tendsto.prodMk_nhds (Metric.tendsto_nhds.mpr ?_) hy
    intro C hc
    filter_upwards [rest_close J hx hy le_rfl (half_pos hc)] with i hi
    simp only [dist_eq_norm,prepare,add_sub_cancel_left]
    exact (lift_entry h.hh hi).2.trans_lt (half_lt_self hc)
  filter_upwards [rest_close J hx hy le_rfl one_pos] with i hi
  change down p (flat (center p B.b) + liftEntry p (rest p m (xs i) - flat (center p B.b))) =
    rest p m (xs i)
  rw [← downCLM_eq_down h.hh,map_add,downCLM_eq_down,downCLM_eq_down,down_flat h.hh,
    (lift_entry h.hh hi).1,add_sub_cancel]

lemma center_interior (p : Model) (B : Box) (hr : 0 < a) (hd : 0 < δ) :
    interiorData p ⟨B.b,B.ρ,a,δ⟩ (centerPair p B) :=
  ⟨avg_flat _,by simpa [centerPair] using hr,by simpa [centerPair] using hd⟩

lemma prepare_interior (J : Upper.Context h) (hx : ∀ᶠ i in l, xs i ∈ ball p B)
    (hy : Tendsto (fun i => (xs i).2) l (𝓝 (flat B.b))) (hr : 0 < a) (hd : 0 < δ) :
    ∀ᶠ i in l, interiorData p ⟨B.b,B.ρ,a,δ⟩ (prepare p B m (xs i)) ∧
      fixed p m (prepare p B m (xs i)) := by
  obtain ⟨hu,hf⟩ := prepare_limit J hx hy
  filter_upwards [hx,hu.eventually (center_interior p B hr hd).near,hf] with i hi he hf'
  exact ⟨he hi.1,hf'⟩

end FoldExit.Stationary
