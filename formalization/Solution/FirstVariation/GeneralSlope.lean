module

public import Solution.Coupling.MeasuredTrace

@[expose] public section

/-! # The two directional derivatives of a smooth reaction on the spatial phase space -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.FirstVariation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.LocalFlow FoldExit.Tails FoldExit.Dual FoldExit.Leakage
open FoldExit.Span FoldExit.Shift FoldExit.Sensitivity FoldExit.Injection
open FoldExit.Deep FoldExit.Kick FoldExit.Kernel FoldExit.Convolution MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {W : Sensitivity.Domain ip B m} {r : Run}
  {u v w z u₀ v₀ : X} {U V f g : ℝ → X} {R S : ℝ → ℝ}
  {e l h₁ : ℕ → ℝ} {ys : ℕ → Input} {N : ℕ → ℕ} {fast : Bool}
  {F G : ℕ → ℝ → X} {a₁ b₁ : ℝ → ℝ → X →L[ℝ] X}
  {P₁ P₂ : ℕ → ℝ → X →L[ℝ] X}
variable {D : Trial p ε T w}
  {tr : ∀ i, Trial p (e i) (τ/e i) w}
variable {err : ℕ → ℝ → ℝ}
open FoldExit.Probe
open FoldExit.Separation hiding mass
variable {R₁ : Linearized W (down p x.2)}
variable {hl : 0 < p.L}
open FoldExit.Coupling FoldExit.Relaxation FoldExit.Recovery FoldExit.Regularize
variable {φ : Reaction} {ξ η : X}

def rate (hl : 0 < p.L) (φ : Reaction) (ε : ℝ) (u v ξ η : X) :=
  mulXCLM p hl (react p (dx φ) ε u v) ξ + mulXCLM p hl (react p (dy φ) ε u v) η

lemma slope_formula (hl : 0 < p.L) (hf : regularOn φ δ) (hr : Range p δ C ε u v) (ξ η : X) :
    fderiv ℝ (fun q : ℝ × X × X => react p φ q.1 q.2.1 q.2.2) (ε,u,v) (0,ξ,η) =
      rate hl φ ε u v ξ η := by
  have hs : ∀ a ∈ domK p, ContDiffAt ℝ ∞ φ (value p u a,value p v a,ε) :=
    fun a _ => hf _ (hr.inside hl a)
  ext j
  unfold react
  rw [fderiv_pointwise_coord hl hs,← analysis_value_eq hl (rate hl φ ε u v ξ η) j]
  unfold analysis
  congr 2
  refine intervalIntegral.integral_congr ?_
  intro a ha
  rw [uIcc_of_le (by linarith only [hl])] at ha
  apply congrArg (· * mode p j a)
  rw [rate,value_add hl,mulXCLM_apply,mulXCLM_apply,value_mulX hl _ _ ha,value_mulX hl _ _ ha,
    react_value hl (hf.partial (1,0,0)) hr ha,react_value hl (hf.partial (0,1,0)) hr ha]
  have he : (value p ξ a,value p η a,(0:ℝ)) =
      value p ξ a • ((1,0,0):State) + value p η a • ((0,1,0):State) := by simp
  dsimp only
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm (value p ξ a),
    mul_comm (value p η a)]
  rfl

lemma rate_curve (hl : 0 < p.L) (hf : regularOn φ δ) (hr : Range p δ C ε (U t) (V t))
    (hu : HasDerivAt U ξ t) (hv : HasDerivAt V η t) :
    HasDerivAt (fun s => react p φ ε (U s) (V s)) (rate hl φ ε (U t) (V t) ξ η) t := by
  have hs : ∀ a ∈ domK p, ContDiffAt ℝ ∞ φ (value p (U t) a,value p (V t) a,ε) :=
    fun a _ => hf _ (hr.inside hl a)
  have hd := ((contDiffAt_pointwise hl hs).differentiableAt (by simp)).hasFDerivAt
  rw [← slope_formula hl hf hr]
  exact hd.comp_hasDerivAt t ((hasDerivAt_const t ε).prodMk (hu.prodMk hv))

lemma columns_curve (hR : Smoothing.Region ip δ) (hr : Range p δ C ε (U t) (V t))
    (hu : HasDerivAt U ξ t) (hv : HasDerivAt V η t) :
    HasDerivAt (fun s => FoldExit.F p 0 ε (U s) (V s))
      ((columns p ε (U t) (V t)).top ip.rp.fc.fb.hL ξ η) t ∧
    HasDerivAt (fun s => FoldExit.G p 0 ε (U s) (V s))
      ((columns p ε (U t) (V t)).bottom ip.rp.fc.fb.hL ξ η) t := by
  have hl := ip.rp.fc.fb.hL
  simp only [FoldExit.F,FoldExit.G,proj_zero]
  refine ⟨rate_curve hl hR.fast hr hu hv,?_⟩
  have hg := (QCLM.hasFDerivAt.comp_hasDerivAt t
    (rate_curve hl hR.slow hr hu hv)).const_add (flat (-1))
  simp only [Function.comp_apply,QCLM_eq_Q] at hg
  rw [← QCLM_eq_Q (rate _ _ _ _ _ _ _),rate,map_add] at hg
  exact hg

end FoldExit.FirstVariation
