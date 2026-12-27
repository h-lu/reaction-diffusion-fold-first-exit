module

public import Solution.Defect.UniformLoss

@[expose] public section

/-! # Convergence of the scaled fast difference in the slow-time energy integral -/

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

lemma Series.transient (P : Series A₀ j d α τ N e) :
    Vanishing τ e (units p N α) (fun i => transientError A₀ (N i) j α (e i) (τ/e i)) := by
  obtain ⟨J⟩ := P.context
  have ht := decay_integral J P.base P.high P.zero P.slow P.pos P.time A₀
  refine ⟨P.ready.mono (fun i hi => transient_major hi.wave _),squeeze_zero' ?_ ?_ ht⟩
  · filter_upwards [P.ready,P.scale.ready] with i hi hc
    exact rms2_nn hc.1 P.time.1 hc.2 (transient_major hi.wave _)
  filter_upwards [P.ready,P.scale.ready] with i hi hc
  rw [rms2,inv_mul_le_iff₀ hc.2]
  exact transient_sq hi.wave hi.fixed hi.loss

lemma Series.total (P : Series A₀ j d α τ N e) :
    Vanishing τ e (units p N α) (fun i => totalTerm A₀ (N i) j α (e i) (τ/e i)) :=
  P.steady.add (P.transient.mul (stripC_pos A₀).le) P.scale

abbrev discrepancySize (hl : 0 < p.L) (m : Family) (x : Input)
    (j : ℕ) (α : ℝ) (N : ℕ → ℕ) (e : ℕ → ℝ) (i : ℕ) :=
  diffSize hl m x (waves p false x j α (N i)) (N i) j α (e i)

lemma Series.response (P : Series A₀ j d α τ N e) :
    Vanishing τ e (units p N α) (discrepancySize ip.rp.fc.fb.hL m x j α N e) := by
  have hf := P.mul.mul_const (4*(dissipation p B.b)⁻¹ * pairCost p A₀.L ^ 2)
  have ht := hf.add (P.total.small.const_mul 16)
  rw [zero_mul,mul_zero,add_zero] at ht
  have hr : regularSeq τ e (discrepancySize ip.rp.fc.fb.hL m x j α N e) :=
    P.ready.mono fun i hi => diff_major hi.wave.toMotion _ _ _
  refine ⟨hr,squeeze_zero' ?_ ?_ ht⟩
  · exact (P.scale.ready.and hr).mono fun _ hi => rms2_nn hi.1.1 P.time.1 hi.1.2 hi.2
  filter_upwards [P.scale.ready,P.ready] with i hc hi
  have hm := one_pos.trans_le hi.wave.large.full
  have ha := amp_pos p (N i) P.base.pos
  refine (mul_le_mul_of_nonneg_left hi.energy (inv_pos.mpr hc.2).le).trans_eq ?_
  rw [rms2,mul_add,← mul_assoc (units _ _ _ i)⁻¹ 16,mul_comm _ 16,mul_assoc 16]
  congr 1
  unfold units Separation.mass
  unfold waveAmp at *
  field_simp

end FoldExit.Defect
