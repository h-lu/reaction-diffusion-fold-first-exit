module

public import Solution.Kernel.FastEvolution

@[expose] public section

/-! # Damping and continuous dependence for the fast propagator -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kernel
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Recovery MeasureTheory
variable {p : Model} {s t T a b c d L γ ε τ K C M r z : ℝ} {u v w : X}
  {U V W f g : ℝ → X} {A B D : ℝ → X →L[ℝ] X}
  {i j k : ℕ} {x y e h : ℕ → ℝ} {ξ η : ℕ → X} {α β : ℕ → ℝ → X →L[ℝ] X}

structure Stable (γ : ℝ) (A : ℝ → X →L[ℝ] X) : Prop where
  pos : 0 < γ
  cont : Continuous A
  negative : ∀ s u, ‖A s u - (-γ) • u‖ ≤ γ/2 * ‖u‖

lemma Stable.shift (ha : Stable γ A) (r : ℝ) : Stable γ (fun t => A (r+t)) :=
  ⟨ha.pos,ha.cont.comp (continuous_const.add continuous_id),fun _ => ha.negative _⟩

lemma Stable.decay (ha : Stable γ A) (p : Model) (ht : 0 ≤ t) (u : X) :
    ‖evolution p A u t‖ ≤ Real.exp (-(γ/2)*t)*‖u‖ := by
  have hU := evolution_spec p ha.cont u ht
  have h₁ := Recovery.damped ha.pos (le_refl (0:ℝ)) hU (ha.cont.continuousOn.clm_apply hU.2.1)
    (fun x _ => (ha.negative x _).trans (le_add_of_nonneg_right le_rfl)) (right_mem_Icc.mpr ht)
  simpa only [mul_zero,add_zero,sub_zero] using h₁

lemma Stable.contract (ha : Stable γ A) (p : Model) (ht : 0 ≤ t) (u : X) :
    ‖evolution p A u t‖ ≤ ‖u‖ :=
  (ha.decay p ht u).trans (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (half_pos ha.pos).le) ht)))

lemma Stable.difference (ha : Stable γ A) (s : ℝ)
    (hs : ‖A s-B s‖ ≤ c) (hc : 0 ≤ c) (hv : ‖v‖ ≤ ‖w‖) (u : X) :
    ‖A s u - B s v - (-γ) • (u-v)‖ ≤ γ/2 * ‖u-v‖ + c*‖w‖ := by
  have h := ((A s - B s).le_of_opNorm_le hs v).trans (mul_le_mul_of_nonneg_left hv hc)
  have he : A s u - B s v - (-γ) • (u-v) =
      (A s (u-v)-(-γ) • (u-v)) + (A s-B s) v := by
    rw [map_sub,sub_apply]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (ha.negative _ _) h)

lemma Stable.compare (ha : Stable γ A) (hb : Stable γ B) (p : Model) (u v : X)
    (ht : 0 ≤ t) (hc : 0 ≤ c) (hd : ∀ s ∈ Icc 0 t, ‖A s-B s‖ ≤ c) :
    ‖evolution p A u t-evolution p B v t‖ ≤ ‖u-v‖ + 2/γ*(c*‖v‖) := by
  have hU := evolution_spec p ha.cont u ht
  have hV := evolution_spec p hb.cont v ht
  have h₁ := ha.cont.continuousOn.clm_apply hU.2.1
  have h₂ := hb.cont.continuousOn.clm_apply hV.2.1
  have h₃ : Real.exp (-(γ/2)*(t-0)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos ha.pos).le) (sub_nonneg.mpr ht))
  have hh := Recovery.damped ha.pos (mul_nonneg hc (norm_nonneg v)) (mild_sub hU hV)
    (h₁.sub h₂) (fun s hs => ha.difference s (hd s hs) hc (hb.contract p hs.1 v)
      (evolution p A u s)) (right_mem_Icc.mpr ht)
  exact hh.trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _) h₃) le_rfl)

end FoldExit.Kernel
