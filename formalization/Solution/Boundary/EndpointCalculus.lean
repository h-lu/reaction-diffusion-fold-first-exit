module

public import Solution.Boundary.SecondDifference

@[expose] public section

/-! # Chain and product rules at the Neumann endpoint -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Boundary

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

variable {F G : ℝ → ℝ}

lemma second.mul (hf : second F a) (hg : second G b) (hc : ContinuousAt G 0) :
    second (fun t => F t * G t) (a * G 0 + F 0 * b) := by
  unfold second at *
  refine ((hf.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)).add (hg.const_mul _)).congr ?_
  intro t
  ring

lemma second.add (hf : second F a) (hg : second G b) :
    second (fun t => F t + G t) (a+b) := by
  unfold second at *
  refine (hf.add hg).congr ?_
  intro t
  ring

lemma second.zero (hf : second F a) (hz : F 0 = 0)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), F t = 0) : a = 0 := by
  unfold second at hf
  apply tendsto_nhds_unique hf
  exact tendsto_const_nhds.congr' (he.mono fun t ht => by simp only [ht,hz,sub_zero,mul_zero])

def pair (hl : 0 < p.L) (u v : X) : State := (atLeft hl u,atLeft hl v,0)

def sample (p : Model) (u v : X) (t : ℝ) : State :=
  (value p u (edge p+t),value p v (edge p+t),0)

lemma second_reaction (hl : 0 < p.L) (hu : lap p u u') (hv : lap p v v')
    (hf : DifferentiableAt ℝ φ (pair hl u v)) :
    second (fun t => φ (sample p u v t)) (fderiv ℝ φ (pair hl u v) (pair hl u' v')) := by
  let d := fun t => sample p u v t - pair hl u v
  have h₀ : sample p u v 0 = pair hl u v := by simp only [sample,pair,atLeft_apply,add_zero]
  have hc : Continuous (sample p u v) :=
    ((continuous_value hl u).comp (continuous_const.add continuous_id)).prodMk
      (((continuous_value hl v).comp (continuous_const.add continuous_id)).prodMk continuous_const)
  have hd : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [h₀,sub_self] using ((hc.tendsto 0).sub_const (pair hl u v)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have hh : Tendsto (fun t => (2/t^2) • d t) (𝓝[>] (0:ℝ)) (𝓝 (pair hl u' v')) := by
    have h₁ := second_trace hl hu
    have h₂ := second_trace hl hv
    unfold second at h₁ h₂
    simp only [add_zero] at h₁ h₂
    have hz : Tendsto (fun t : ℝ => (2/t^2)*(0-0)) (𝓝[>] (0:ℝ)) (𝓝 0) := by simp
    exact h₁.prodMk_nhds (h₂.prodMk_nhds hz)
  refine ((hasFDerivWithinAt_univ.mpr hf.hasFDerivAt).lim hd
    (Eventually.of_forall fun _ => mem_univ _) hh).congr ?_
  intro t
  dsimp only
  rw [h₀,smul_eq_mul,show pair hl u v + d t = sample p u v t from add_sub_cancel _ _]

lemma second_factor (hl : 0 < p.L) (hu : lap p u u') (hv : lap p v v') (hw : lap p w w')
    (hf : DifferentiableAt ℝ φ (pair hl u v)) :
    second (fun t => φ (sample p u v t) * value p w (edge p+t))
      (fderiv ℝ φ (pair hl u v) (pair hl u' v') * atLeft hl w + φ (pair hl u v) * atLeft hl w') := by
  have hc : Continuous (fun t => value p w (edge p+t)) :=
    (continuous_value hl w).comp (continuous_const.add continuous_id)
  simpa only [sample,add_zero,pair,atLeft_apply] using
    (second_reaction hl hu hv hf).mul (second_trace hl hw) hc.continuousAt

end FoldExit.Boundary
