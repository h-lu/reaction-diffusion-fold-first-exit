module

public import Solution.Expansion.QuadraticChange

@[expose] public section

/-! # Uniform single-packet bounds for both types of initial perturbation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Expansion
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

def remainderSize (p : Model) (L : ℝ) (n : ℕ) (α : ℝ) :=
  L * (height p p.h n α / Real.sqrt (q p n))

def totalSize (p : Model) (L : ℝ) (n : ℕ) (α : ℝ) :=
  remainderSize p L n α + 2 * height p p.h n α

lemma pure_heat (P : Perturbation h x y ε T fast p.h n j α) (ht : 0 ≤ t) :
    heat p (1*t) (initialU p x y) = freeU p fast n j α ε t ∧
    heat p (ε*t) (initialV p x y) = freeV p fast n j α ε t := by
  rw [P.input,(pair_initial h.hh).1,(pair_initial h.hh).2]
  cases fast
  · refine ⟨?_,rfl⟩
    simp only [Bool.false_eq_true,ite_false,freeU,
      ← heatCLM_eq_heat p _ (mul_nonneg zero_le_one ht),map_zero]
  refine ⟨rfl,?_⟩
  simp only [ite_true,freeV,← heatCLM_eq_heat p _ (mul_nonneg P.param.1.le ht),map_zero]

lemma packet_fit (P : Perturbation h x y ε T fast p.h n j α) (hK : Gain K) (ht : t ∈ Icc 0 T) :
    let L := residualCost K (dissipation p B.b) h.L
    let A := remainderSize p L n α
    let C := totalSize p L n α
    let M := energyEnvelope p m x y ε fast p.h n α t
    let r := m.run 0 ε x
    let r' := m.run 0 ε y
    M ≤ C ∧ PairFit p (modulus p (ip.R_inc+ip.R_inc) C) A M (r'.u t - r.u t)
      (r'.v t - r.v t) (freeU p fast n j α ε t) (freeV p fast n j α ε t) := by
  intro L A C M r r'
  obtain ⟨hf,hg⟩ := pure_heat P ht.1
  have hz := (P.budget 0).1
  have hh := activity_le (m:=m) hz ht
  have hi := hz.2 t ht
  have ha := P.energy_error hK ht
  have he := envelope_le p n (speed_pos fast P.param.1).le
    (waveSize_nn p p.h n 0 P.amp) ht.1
  have hm : M ≤ C := add_le_add ha (he.trans_eq (by simp [waveSize]))
  have hy : l2 p (freeU p fast n j α ε t) + l2 p (freeV p fast n j α ε t) ≤ M := by
    rw [hf,hg] at hi
    exact hi.trans (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  simp only [Convolution.component,restU,restV,Injection.residual,hf,hg,
    Injection.du,Injection.dv,errU,errV,proj_zero] at ha hh
  have hu := (le_add_of_nonneg_right (norm_nonneg _)).trans hh
  have hv := (le_add_of_nonneg_left (norm_nonneg _)).trans hh
  have h₁ := (P.pair ht).data
  have hl := ip.rp.fc.fb.hL
  exact ⟨hm,hu,hv,(le_add_of_nonneg_right (norm_nonneg _)).trans hy,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hy,
    (le_add_of_nonneg_right (norm_nonneg _)).trans ha,(le_add_of_nonneg_left (norm_nonneg _)).trans ha,
    fun a _ => value_modulus hl ((norm_sub_le _ _).trans (add_le_add h₁.finish.fast h₁.start.fast))
      (hu.trans hm) a,
    fun a _ => value_modulus hl ((norm_sub_le _ _).trans (add_le_add h₁.finish.slow h₁.start.slow))
      (hv.trans hm) a,modulus_nn hl _ _⟩

end FoldExit.Expansion
