module

public import Solution.Profiles.SpatialDerivative

@[expose] public section

/-! # A normalized mode along the first quarter of a period -/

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


def arc (p : Model) (j : ℕ) (t : ℝ) := edge p + t / wave p j
def cosine (p : Model) (j : ℕ) := Sampling.factor p j • axis j
def primary (p : Model) (j : ℕ) : Input := (cosine p j, μ p j • cosine p j)

lemma wave_pos (hl : 0 < p.L) (hj : 0 < j) : 0 < wave p j := by
  unfold wave; positivity

lemma arc_mem (hl : 0 < p.L) (hj : 0 < j) (ht : t ∈ Icc 0 Real.pi) :
    arc p j t ∈ domK p := by
  have hw := wave_pos hl hj
  have hm : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hq : t / wave p j ≤ p.L := by
    apply (div_le_iff₀ hw).mpr
    rw [wave,mul_div_cancel₀ _ hl.ne']
    exact ht.2.trans (le_mul_of_one_le_left Real.pi_pos.le hm)
  unfold arc edge
  exact ⟨le_add_of_nonneg_right (div_nonneg ht.1 hw.le),by linarith⟩

lemma quarter_mem (hl : 0 < p.L) (hj : 0 < j) (ht : t ∈ Icc 0 stop) :
    arc p j t ∈ domK p :=
  arc_mem hl hj ⟨ht.1,ht.2.trans (by unfold stop; linarith [Real.pi_pos])⟩

lemma arc_deriv (p : Model) (j : ℕ) (t : ℝ) : HasDerivAt (arc p j) (wave p j)⁻¹ t := by
  rw [← one_div]
  exact ((hasDerivAt_id' t).div_const (wave p j)).const_add (edge p)

lemma along (hl : 0 < p.L) (hu : lap p u v) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun a => value p u (arc p j a)) (flux p u (arc p j t) / wave p j) t := by
  rw [div_eq_mul_inv]
  exact (field_deriv hl hu _).comp t (arc_deriv p j t)

lemma along_flux (hl : 0 < p.L) (hu : lap p u v) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun a => flux p u (arc p j a) / wave p j)
      (value p v (arc p j t) / μ p j) t := by
  apply (((flux_deriv hl hu _).comp t (arc_deriv p j t)).div_const _).congr_deriv
  simp only [show μ p j = (wave p j)^2 from rfl,div_eq_mul_inv]
  ring

lemma cosine_value (hl : 0 < p.L) (hj : 0 < j) (t : ℝ) :
    value p (cosine p j) (arc p j t) = Real.cos t := by
  rw [cosine,value_smul,Sampling.axis_value,mode,ite_eq_right hj.ne']
  have hw := (wave_pos hl hj).ne'
  have he : j * Real.pi * (arc p j t+p.L/2) / p.L = t := by
    rw [arc,edge,neg_add_cancel_comm]
    rw [mul_comm ((j:ℝ)*Real.pi),mul_div_assoc]
    exact div_mul_cancel₀ t hw
  rw [he,Sampling.factor]
  have hq := (Real.sqrt_pos.mpr (q_pos p j)).ne'
  field_simp

lemma cosine_lap (p : Model) (j : ℕ) :
    lap p (cosine p j) (-μ p j • cosine p j) := by
  rw [cosine,smul_comm (-μ p j)]
  exact smul_lap (lap_axis _ _) _

lemma cosine_speed (hl : 0 < p.L) (hj : 0 < j) (t : ℝ) :
    flux p (cosine p j) (arc p j t) / wave p j = -Real.sin t := by
  have hd := along hl (cosine_lap p j) j t
  rw [funext (cosine_value hl hj)] at hd
  exact hd.unique (Real.hasDerivAt_cos t)

lemma primary_mean (p : Model) (hj : 0 < j) : avg (primary p j).1 = 0 := by
  simp [primary,cosine,avg,axis_apply,hj.ne]

lemma primary_shape (p : Model) (j : ℕ) : shape p (primary p j) := by
  refine ⟨?_,?_,?_⟩
  · refine SmoothInput.finite_smooth (u:=0) p ⟨j+1,?_⟩
    intro i hi
    simp [primary,cosine,axis_apply,show i ≠ j by omega]
  · refine SmoothInput.finite_smooth (u:=0) p ⟨j+1,?_⟩
    intro i hi
    simp [primary,cosine,axis_apply,show i ≠ j by omega]
  · simpa only [primary,neg_smul] using cosine_lap p j

end FoldExit.Profiles
