module

public import Solution.Density.UniformGenerator

public section

/-! # Variation of the terminal normal along moving input directions -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Density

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


open FoldExit.Dual FoldExit.Stationary
variable {G : ℝ → X →L[ℝ] X} {U V f g : ℝ → X}
  {P : Evolution p T K G} {H : Correction.Patch h}

open FoldExit.Homogeneous FoldExit.Curvature
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X}

lemma down_limit (hh : 1 ≤ p.h) (hv : Tendsto vs l (nearMean b)) :
    Tendsto (fun i => down p (vs i)) l (𝓝 (flat b)) := by
  have hf : Tendsto vs l (𝓝 (flat b)) := hv.mono_right nhdsWithin_le_nhds
  have hd := ((downCLM p hh).continuous.tendsto _).comp hf
  simpa only [Function.comp_def,downCLM_eq_down,down_flat hh] using hd

lemma down_step (hh : 1 ≤ p.h) (hv : Tendsto vs l (nearMean b)) :
    ∀ᶠ i in l, flat b + Q (down p (vs i) - flat b) = down p (vs i) := by
  filter_upwards [hv.eventually (show ∀ᶠ v in nearMean b, avg v = b from self_mem_nhdsWithin)]
    with i hi
  rw [← QCLM_eq_Q,map_sub,QCLM_eq_Q,QCLM_eq_Q,flat_Q,sub_zero,
    Q,avg_down hh,hi,add_sub_cancel]

lemma normal_variation_limit (ha : admissible p) (P : Linearized W (flat B.b))
    (hh : 1 ≤ p.h) (hv : Tendsto vs l (nearMean B.b))
    (hd : Tendsto (fun i => r i • (down p (vs i) - flat B.b)) l (𝓝 w)) :
    Tendsto (fun i => r i • (normal ip (orbit m (down p (vs i)))-avgCLM))
      l (𝓝 (Curvature.hessian ip (fieldD P w))) := by
  have h₀ : (orbit m (flat B.b + Q 0)).v = 0 := by
    rw [← QCLM_eq_Q,map_zero,add_zero]
    exact central_field W
  have hh' := (flat_member W).field_variation P
  have he := (normal_regular W).hasFDerivAt
  rw [← h₀] at he
  have hz := (down_limit hh hv).sub_const (flat B.b)
  rw [sub_self] at hz
  have ht := (hasFDerivWithinAt_univ.mpr (he.comp (0:X) hh')).lim
    hz
    (Eventually.of_forall fun _ => mem_univ _) hd
  simp only [Function.comp_apply,zero_add,h₀,flat_normal ha W,
    ContinuousLinearMap.comp_apply] at ht
  refine ht.congr' ?_
  filter_upwards [down_step hh hv] with i hi
  rw [hi]

lemma velocity_at_center (J : Upper.Context h) (hw : B.δ < W.radius)
    (hv : Tendsto vs l (nearMean B.b)) :
    Tendsto (fun i => (orbit m (down p (vs i))).V) l (𝓝 (orbit m (flat B.b)).V) := by
  obtain ⟨C,hc,hb⟩ := h.shapes 4
  have he := (hv.eventually (nearby J one_pos)).mono fun i hi => hi.1
  have hs : Sob p 4 (orbit m (flat B.b)).v C := by
    have ht : Sob p 4 (orbit m (down p (flat B.b))).v C := (hb 0 _ (Stationary.center_mem J)).slow
    rwa [down_flat h.hh] at ht
  have hm : ∀ᶠ i in l, Member W (down p (vs i)) := by
    filter_upwards [he] with i hi
    exact ball_member (x:=constantFast p B (vs i)) h.hh hw hi
  refine velocity_limit (flat_member W) (down_limit h.hh hv) hm hc hs ?_
  filter_upwards [he] with i hi
  exact (hb 0 (constantFast p B (vs i)) hi).slow

end FoldExit.Density
