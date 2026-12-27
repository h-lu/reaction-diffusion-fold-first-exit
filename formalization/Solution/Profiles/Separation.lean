module

public import Solution.Profiles.ZeroTerminal

public section

/-! # Nonvanishing without an intersection assumption on the two active sets -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Profiles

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


open FoldExit.Dual FoldExit.Stationary FoldExit.Homogeneous FoldExit.Curvature FoldExit.Density
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X} {u' v' w' z' : X}

open FoldExit.Boundary FoldExit.ArcTest
variable {q₀ : Plane} {u₀ v₀ : ℝ} {ψ₀ : ℝ → ℝ}


lemma stop_tends (hl : 0 < p.L) :
    Tendsto (fun j => arc p j stop) atTop (𝓝 (edge p)) := by
  have hw : Tendsto (wave p) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const Real.pi_pos).atTop_div_const hl
  simpa only [arc,add_zero] using (hw.const_div_atTop stop).const_add (edge p)

lemma stop_interior (hl : 0 < p.L) :
    ∀ᶠ j in atTop, arc p j stop ∈ Ioo (edge p) (p.L/2) := by
  have ht : edge p < p.L/2 := by unfold edge; linarith
  filter_upwards [(stop_tends hl).eventually_lt_const ht,eventually_gt_atTop 0] with j hj hk
  exact ⟨lt_add_of_pos_right _ (div_pos stop_pos (wave_pos hl hk)),hj⟩

theorem separation (ha : admissible p) : separates p := by
  intro ip B m E b θ I h J W hw hy d hs hi
  obtain ⟨F⟩ := frame_exists h W hy 0 0
  have hl := ip.rp.fc.fb.hL
  have hf := weight_regular h.W.region h.W.region.fast false d
  have hg := weight_regular h.W.region h.W.region.slow false d
  have he := active_fast J hy hs
  apply conflict ha J hw hy hs
  filter_upwards [stop_interior hl,(stop_tends hl).eventually (rank_near_edge F)] with j ht hd
  exact terminal F ha J hw (Ioo_subset_Icc_self ht) hd he (stop_at_active ha J hw hy hf hg hi ht)

theorem joint_criteria (ha : admissible p) :
    nonAffine p (fun D f s d => sharp p D f s d ∧ targets p D f d) :=
  Boundary.criteria ha (separation ha)

end FoldExit.Profiles
