module

public import Solution.Defect.CoupledShell

@[expose] public section

/-! # A two-field fit at the amplified fast scale -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Defect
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
open FoldExit.Coupling FoldExit.FirstVariation FoldExit.SmoothInput
variable {φ : Reaction} {lam : Option ℝ} {r₀ : ℝ} {ts : ℕ → ℝ}
variable {φ₀ : ℕ → ℕ}
open FoldExit.Background
variable {ψ : Reaction} {Z : X →L[ℝ] X}
open FoldExit.Principal
variable {z₀ : ℝ × ℝ} {u' v' ξ η : X}
variable {w' : X} {c₀ : ℝ}
open FoldExit.Expansion
variable {D₀ : ℝ}
variable {A₀ : Damped.Constants h x}
open FoldExit.Damped FoldExit.Homogeneous
open FoldExit.Packets hiding packet
variable {hγ : 0 < γ} {z₁ : ℕ → X}
open FoldExit.Carrier
variable {H₀ : Coupling.Columns} {ξ₀ η₀ ρ₀ : X} {a₀ c₁ D₁ D₂ : ℝ}
variable {Y₁ Y₂ : ℕ → ℝ → ℝ} {ω₀ : ℕ → ℝ}

structure Fit (p : Model) (a A C M : ℝ) (u v u' v' : X) : Prop where
  sizeU : l2 p (M • u) ≤ C
  sizeV : l2 p v ≤ C
  refU : l2 p u' ≤ C
  refV : l2 p v' ≤ C
  errU : l2 p (M • u - u') ≤ A
  errV : l2 p (v-v') ≤ A
  smallU : Expansion.small p u a
  smallV : Expansion.small p v a
  nn : 0 ≤ a

def weakMod (A : Damped.Constants h x) (n : ℕ) (α : ℝ) :=
  modulus p (ip.R_inc+ip.R_inc) (totalSize p (rough h A.K) n α)

lemma slow_fit (P : Perturbation h x y ε T false p.h n j α) (ht : t ∈ Icc 0 T) :
    l2 p (Injection.dv m x y ε t - packet p false n j α ε t) ≤
      slowC h * (waveAmp p n α / μ p n) := by
  have hh := P.slow_error (k:=0) (by omega) ht
  have he := (pure_heat P ht.1).2
  simp only [Convolution.component,restV,Injection.residual,he,freeV,Bool.false_eq_true,ite_false,
    duration,waveSize,pow_zero,Real.sqrt_one,div_one] at hh
  exact hh.trans_eq (by unfold slowC waveAmp; ring)

lemma firm_fit (P : Snapshot A₀ y ε T d n j α t) :
    let r := m.run 0 ε x
    let r' := m.run 0 ε y
    let z := packet p false n j α ε t
    Fit p (weakMod A₀ n α) (departure A₀ y n j α ε T t) (combined A₀ y n j α ε T t)
      (μ p n) (r'.u t - r.u t) (r'.v t - r.v t)
      ((Coupling.actual p ε r t).second ip.rp.fc.fb.hL z) z := by
  intro r r' z
  let D := departure A₀ y n j α ε T t
  let Y := shell p m x y ε n α t
  let U := (Coupling.actual p ε r t).second ip.rp.fc.fb.hL z
  have hl := ip.rp.fc.fb.hL
  obtain ⟨_,hb⟩ := packet_fit P.wave A₀.smooth P.time
  have hz : l2 p z ≤ Y := hb.refV
  have hy := (shell_major P.wave).nn _ P.time
  have hc := (A₀.control P.wave.toMotion t P.time).fv
  have hu : l2 p U ≤ A₀.L * Y := by
    rw [l2,show U = mulXCLM p hl (Coupling.actual p ε r t).fv z from rfl,
      mulXCLM_apply,Dual.mul_eq hl]
    exact (hc.apply hl (by decide : 1 ≤ 3+2) z).trans (mul_le_mul_of_nonneg_left hz A₀.lip.le)
  have h₁ := P.gap.1
  have h₂ := slow_fit P.wave P.time
  have hD : 0 ≤ D := add_nonneg (add_nonneg (norm_nonneg _) ((norm_nonneg _).trans h₁))
    ((norm_nonneg _).trans h₂)
  have hx : Y ≤ (1+A₀.L)*Y + D :=
    (le_mul_of_one_le_left hy (le_add_of_nonneg_right A₀.lip.le)).trans
      (le_add_of_nonneg_right hD)
  have hU := hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le) hy)
  have hv : l2 p (fastDiff p m x y n ε t - U) ≤ D := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (lower p 1 (fastDiff p m x y n ε t))
      (lower p 1 (refField hl m x n j α ε t)) (lower p 1 U)
    rw [norm_sub_rev (lower p 1 (refField hl m x n j α ε t)) (lower p 1 U),← map_sub,← map_sub,← map_sub] at hh
    exact hh.trans ((add_le_add le_rfl h₁).trans
      (le_add_of_nonneg_right ((norm_nonneg _).trans h₂)))
  have hsize : l2 p (fastDiff p m x y n ε t) ≤ (1+A₀.L)*Y+D := by
    rw [l2,map_sub] at hv
    rw [add_comm]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hv hU)
  have hv' := h₂.trans (le_add_of_nonneg_left (add_nonneg
    (show 0 ≤ diffSize hl m x y n j α ε t from norm_nonneg _) ((norm_nonneg _).trans h₁)))
  simp only [fastDiff,Injection.du,Injection.dv,errU,errV,proj_zero] at hv hsize hv'
  exact ⟨hsize,hb.sizeV.trans hx,hU.trans (le_add_of_nonneg_right hD),hz.trans hx,hv,hv',
    hb.smallU,hb.smallV,hb.nn⟩

end FoldExit.Defect
