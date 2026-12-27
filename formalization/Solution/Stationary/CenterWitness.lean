module

public import Solution.Stationary.ModalTest

@[expose] public section

/-! # Stationary witnesses with a nonzero limiting time differential -/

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


open FoldExit.Homogeneous FoldExit.Curvature FoldExit.Separation

def direct (p : Model) (B : Box) (fast : Bool) (d : ℕ) :=
  detectedAtCenter p B (Principal.weight p fast d p.f) (Principal.weight p fast d p.g)

lemma center_response (J : Upper.Context h) (ha : FoldExit.allowed lam)
    (hc : direct p B fast d) :
    ∃ j > 0, weightAt ip B m j ≠ 0 ∧
      effective ip.rp.fc.fb.hL m fast d lam j (centerPair p B) j ≠ 0 := by
  obtain ⟨j,hj,hw,hn⟩ := modal_test ip.rp.fc.fb.hL ip m hc
  refine ⟨j,hj,hw,?_⟩
  have ht : tiny p B.b b (centerPair p B) := by simp [tiny,centerPair,h.near.pos.le]
  have hs := (center_fixed J).formula J (center_mem J) ht ha fast d j
  simp only [rest,centerPair,down_flat h.hh,(Memory.lower_at_flat J.box.layer).2] at hs
  have he := action_mode J (weight_regular h.W.region h.W.region.fast fast d)
    (weight_regular h.W.region h.W.region.slow fast d) hj (Sampling.pattern p j)
  have hp : Sampling.pattern p j j ≠ 0 := by
    rw [Sampling.pattern,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,flat_apply,ite_eq_right hj.ne',axis_apply,ite_eq_left rfl,mul_one,zero_add]
    exact (Sampling.factor_pos p j).ne'
  have hn' := right_ne_zero_of_mul (he.trans_ne (mul_ne_zero hn hp))
  rw [centerPair,hs,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero (by norm_num) hn'

theorem witness_of_direct (ha : admissible p) (J : Upper.Context h) (hw : B.δ < W.radius)
    (hc : direct p B fast d) : PositiveIndex.Witness h d fast := by
  intro a hr δ hd lam hlam D F
  obtain ⟨j,hj,hk,hn⟩ := center_response J hlam hc
  let xs := entryRay p B.b j
  let ys := fun t => prepare p B m (xs t)
  have hx : ∀ᶠ t in 𝓝 (0:ℝ), xs t ∈ ball p B := entry_ray_near p B hj J.fast.le J.slow
  have hy : Tendsto (fun t => (xs t).2) (𝓝 0) (𝓝 (flat B.b)) := by
    have ht : Continuous (fun t : ℝ => flat B.b + t • elevated p j) := by fun_prop
    simpa only [xs,entryRay,zero_smul,add_zero] using ht.tendsto (0:ℝ)
  have hu := (prepare_limit J hx hy).1
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), interiorData p D (ys t) ∧ fixed p m (ys t) :=
    prepare_interior J hx hy hr.1 hd.1
  have hv : Tendsto ys (𝓝[≠] 0) (𝓝[ball p D] (centerPair p B)) :=
    (tendsto_nhdsWithin_iff.mpr ⟨hu,ht.mono fun _ hi => hi.1.mem⟩).mono_left nhdsWithin_le_nhds
  have hf : Tendsto (fun t => F j (ys t)) (𝓝[≠] 0) (𝓝 (F j (centerPair p B))) :=
    ((center_fixed J).continuous J hr.2 hd.2 (center_interior p B hr.1 hd.1).mem
      hlam fast d j).tendsto.comp hv
  have hvis := Sampling.distinct_ray ha h hw J.fast.le J.slow hj hk hf hn
  obtain ⟨t,⟨hi,he⟩,hz⟩ := ((ht.filter_mono (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))).and hvis).exists
  refine ⟨j,hj,ys t,hi,he.continuous J hr.2 hd.2 hi.mem hlam fast d j,?_⟩
  change (derivative B m (down p (entryRay p B.b j t).2) (F j (ys t))).1 ≠ 0
  rw [entry_down h.hh hj]
  exact hz.1

end FoldExit.Stationary
