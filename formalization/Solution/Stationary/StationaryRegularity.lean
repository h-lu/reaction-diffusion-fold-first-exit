module

public import Solution.Stationary.StationaryFormula

@[expose] public section

/-! # Continuity of stationary entries in the prescribed Sobolev norm -/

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


def centerPair (p : Model) (B : Box) : Input := (flat (center p B.b), flat B.b)

lemma center_mem (J : Upper.Context h) : centerPair p B ∈ ball p B :=
  ⟨avg_flat _,by simpa [centerPair] using J.fast.le,by simpa [centerPair] using J.slow.le⟩

lemma center_fixed (J : Upper.Context h) : fixed p m (centerPair p B) := by
  simp only [fixed,centerPair,rest,down_flat h.hh,(Memory.lower_at_flat J.box.layer).2]

lemma rest_lap (h : Setup ip B m E b θ I) (hx : x ∈ ball p B) :
    lap p (rest p m x) (-react p p.f 0 (rest p m x) (down p x.2)) := by
  have hr := input_red h.H 0 hx
  have ht := hr.red.2.2.1 0 (left_mem_Icc.mpr hr.red.1.le)
  rw [hr.red.2.1.1,proj_zero,← h.H.graph] at ht
  have he := (lower_equilibrium (h.H.charts 0) ht).2
  rw [FoldExit.F,proj_zero] at he
  exact he

lemma rest_gain (J : Upper.Context h) (hx : x ∈ ball p B)
    (hu : Sob p k (rest p m x - flat (center p B.b)) C)
    (hf : Sob p k (react p p.f 0 (rest p m x) (down p x.2) -
      flat (p.f (center p B.b,B.b,0))) K) :
    Sob p (k+2) (rest p m x - flat (center p B.b)) (C+K) := by
  have hc := center_range h.H h.W.region h.hh J.fast.le J.slow.le
  have hz := rest_lap h (center_mem J)
  simp only [rest,centerPair,down_flat h.hh,(Memory.lower_at_flat J.box.layer).2,
    scalar_reaction ip.rp.fc.fb.hL h.W.region.fast hc] at hz
  have hl := lap_subtract (rest_lap h hx) hz
  rw [← neg_sub'] at hl
  exact lap_gain hl hu hf

variable {ι : Type} {l : Filter ι} {xs : ι → Input}

lemma rest_close (J : Upper.Context h) (hx : ∀ᶠ i in l, xs i ∈ ball p B)
    (hy : Tendsto (fun i => (xs i).2) l (𝓝 (flat B.b))) (hk : k ≤ p.h-1)
    (hc : 0 < C) :
    ∀ᶠ i in l, Sob p k (rest p m (xs i) - flat (center p B.b)) C := by
  induction k generalizing C with
  | zero =>
    have hv := Sampling.down_limit h.hh hy
    rw [down_flat h.hh] at hv
    have hu := (Memory.lower_at_flat J.box.layer).1.tendsto.comp hv
    rw [(Memory.lower_at_flat J.box.layer).2,tendsto_iff_norm_sub_tendsto_zero] at hu
    exact (hu.eventually_le_const hc).mono fun _ hi => sob_zero.mpr hi
  | succ k ih =>
    have hd := center_range h.H h.W.region h.hh J.fast.le J.slow.le
    obtain ⟨δ,hδ,hb⟩ := center_continuity ip.rp.fc.fb.hL h.W.region.fast hd k (half_pos hc)
    have hk' := (Nat.le_succ _).trans hk
    have hv := tendsto_iff_norm_sub_tendsto_zero.mp hy
    filter_upwards [hx,ih hk' (lt_min (half_pos hc) hδ),hv.eventually_le_const hδ]
      with i hi hu hw
    have hh := data h hi
    have hr : Range p h.R ip.R_inc 0 (rest p m (xs i)) (down p (xs i).2) :=
      ⟨h.W.region.cover,by rw [abs_zero]; exact h.W.region.pos.le,hh.stationary,hh.size.le⟩
    have hy' := ((sob_down h.hh ((xs i).2-flat B.b)).drop hk').mono hw
    rw [← downCLM_eq_down h.hh,map_sub,downCLM_eq_down,downCLM_eq_down,down_flat h.hh] at hy'
    have hf := hb hr (by rw [abs_zero]; exact hδ.le) ⟨hu.mono (min_le_right _ _),hy'⟩
    have hh' := rest_gain J hi (hu.mono (min_le_left _ _)) hf
    rw [add_halves] at hh'
    exact hh'.drop (Nat.le_succ _)

end FoldExit.Stationary
