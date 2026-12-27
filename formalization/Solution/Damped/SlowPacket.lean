module

public import Solution.Damped.VerticalLoss

@[expose] public section

/-! # Uniform fast and slow sizes for initial data in the slow field -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Damped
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

abbrev waveAmp (p : Model) (n : ℕ) (α : ℝ) := height p p.h n α

abbrev shell (p : Model) (m : Family) (x y : Input) (ε : ℝ) (n : ℕ) (α : ℝ) :=
  energyEnvelope p m x y ε false p.h n α

def rough (h : Setup ip B m E b θ I) (K : ℝ) := residualCost K (dissipation p B.b) h.L

lemma rough_pos (h : Setup ip B m E b θ I) (hK : Gain K) : 0 < rough h K :=
  residualCost_pos hK h.W.slope h.W.bound.pos

lemma fast_size (P : Perturbation h x y ε T false p.h n j α) (hK : Gain K) (ht : t ∈ Icc 0 T) :
    l2 p (Injection.du m x y ε t) ≤ rough h K * α / μ p n := by
  obtain ⟨_,hh⟩ := packet_fit P hK ht
  have he := hh.errU
  simp only [freeU,Bool.false_eq_true,ite_false,sub_zero] at he
  simp only [Injection.du,errU,proj_zero]
  refine he.trans ?_
  have hm := one_pos.trans_le P.large.full
  have hr := rough_pos h hK
  have ha := P.amp
  have hq := q_pos p n
  rw [remainderSize,height,div_div,← mul_div_assoc]
  have hd := Real.sqrt_pos.mpr (pow_pos hq p.h)
  refine div_le_div_of_nonneg_left (mul_nonneg hr.le ha) hm ?_
  have hh' : q p n ≤ q p n ^ p.h := le_self_pow₀ (q_ge_one p n) (by have := h.hh; omega)
  exact (show μ p n ≤ q p n from le_add_of_nonneg_left zero_le_one).trans
    ((Real.mul_self_sqrt hq.le).symm.le.trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hh') (Real.sqrt_nonneg _)))

lemma shell_bound (P : Perturbation h x y ε T false p.h n j α) (hK : Gain K) (ht : t ∈ Icc 0 T) :
    shell p m x y ε n α t ≤ (rough h K + 2) * waveAmp p n α := by
  refine (packet_fit P hK ht).1.trans ?_
  rw [totalSize,remainderSize,add_mul]
  have hz := height_nn p p.h n P.amp
  exact add_le_add (mul_le_mul_of_nonneg_left (div_le_self hz
    (Real.one_le_sqrt.mpr (q_ge_one p n))) (rough_pos h hK).le) le_rfl

lemma shell_major (P : Perturbation h x y ε T false p.h n j α) :
    Majorant T (shell p m x y ε n α) :=
  P.toMotion.activity_majorant _ (P.budget 0).1.1

def shellCost (h : Setup ip B m E b θ I) := 2 * (integralCost (dissipation p B.b) h.L + 1)

lemma shellCost_pos (h : Setup ip B m E b θ I) : 0 < shellCost h :=
  mul_pos (by norm_num) (add_pos (integralCost_pos h.W.slope h.W.bound.pos.le) one_pos)

lemma shell_mass (P : Perturbation h x y ε T false p.h n j α) :
    mass ε T (shell p m x y ε n α) ≤ shellCost h * waveAmp p n α / μ p n := by
  refine P.energy_mass.trans_eq ?_
  simp only [duration,Bool.false_eq_true,ite_false,shellCost,waveAmp]
  ring

end FoldExit.Damped
