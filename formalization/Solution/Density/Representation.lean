module

public import Solution.Density.ReducedColumns

@[expose] public section

/-! # Representing a weakly bounded functional by a Sobolev density -/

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


open FoldExit.Homogeneous
variable {F : X →L[ℝ] ℝ}

def pairing (p : Model) (u v : X) := ∑' j, coef p u j * coef p v j

def represents (p : Model) (F : X →L[ℝ] ℝ) (u : X) :=
  ∀ w, F w = pairing p w u

lemma dense_lower (p : Model) (k : ℕ) : DenseRange (lower p k).toLinearMap := by
  intro u
  refine mem_closure_of_tendsto (tendsto_proj u) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : smooth p (proj n u) := by
    apply SmoothInput.finite_smooth (u:=0)
    refine ⟨n,?_⟩
    intro j hj
    simp [proj_apply,hn.ne',not_lt.mpr hj]
  obtain ⟨v,_,hv⟩ := sob_range (SmoothInput.smooth_order hs k)
  exact ⟨v,hv⟩

lemma represent (hm : 0 ≤ M) (hf : ∀ w, |F w| ≤ M * ‖lower p (k+2) w‖) :
    ∃ u : X, represents p F u ∧ Sob p k u M := by
  let e := (lower p (k+2)).toLinearMap
  let f := F.toLinearMap
  have hd : DenseRange e := dense_lower p _
  have hh : ∀ w, ‖f w‖ ≤ M * ‖e w‖ := hf
  let L := f.extendOfNorm e
  let y := (InnerProductSpace.toDual ℝ X).symm L
  have hy : ‖y‖ ≤ M := by
    have hl : ‖L‖ ≤ M := L.opNorm_le_bound hm (LinearMap.norm_extendOfNorm_apply_le hd M hh)
    exact ((InnerProductSpace.toDual ℝ X).symm.norm_map L).trans_le hl
  refine ⟨lower p k y,?_,(sob_lower p k y).mono hy⟩
  intro w
  rw [pairing,← weak_pair,real_inner_comm]
  change f w = inner ℝ ((InnerProductSpace.toDual ℝ X).symm L) (e w)
  rw [InnerProductSpace.toDual_symm_apply]
  exact (LinearMap.extendOfNorm_eq hd ⟨M,hh⟩ w).symm

lemma axis_pair (p : Model) (u : X) (j : ℕ) :
    pairing p (axis j) u = u j / q p j := by
  rw [pairing,L2Inner_eq_inner_invQ,lp.inner_eq_tsum,tsum_eq_single j]
  · change u j * invQCLM p (axis j) j = _
    rw [invQCLM_apply,axis_apply,ite_eq_left rfl,mul_one_div]
  intro i hi
  change u i * invQCLM p (axis j) i = 0
  rw [invQCLM_apply,axis_apply,ite_eq_right hi,zero_div,mul_zero]

lemma represents.coordinate (hf : represents p F u) (j : ℕ) :
    u j = q p j * F (axis j) := by
  rw [hf,axis_pair,mul_div_cancel₀ _ (q_pos _ _).ne']

lemma represents.unique (hf : represents p F u) (hg : represents p F v) : u = v := by
  ext j
  rw [hf.coordinate,hg.coordinate]

end FoldExit.Density
