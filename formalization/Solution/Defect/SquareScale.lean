module

public import Solution.Defect.FastEnergy

@[expose] public section

/-! # A calculus of scaled slow-time square integrals -/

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

def rms2 (ε T ω₀ : ℝ) (R : ℝ → ℝ) := ω₀⁻¹ * mass ε T (fun t => R t ^ 2)

def regularSeq (τ : ℝ) (e : ℕ → ℝ) (Y : ℕ → ℝ → ℝ) :=
  ∀ᶠ i in atTop, Majorant (τ/e i) (Y i)

structure ScaleAt (τ : ℝ) (e ω₀ : ℕ → ℝ) : Prop where
  pos : 0 < τ
  ready : ∀ᶠ i in atTop, 0 < e i ∧ 0 < ω₀ i

structure Vanishing (τ : ℝ) (e ω₀ : ℕ → ℝ) (Y : ℕ → ℝ → ℝ) : Prop where
  regular : regularSeq τ e Y
  small : Tendsto (fun i => rms2 (e i) (τ/e i) (ω₀ i) (Y i)) atTop (𝓝 0)

structure BoundedSq (τ : ℝ) (e ω₀ : ℕ → ℝ) (Y : ℕ → ℝ → ℝ) : Prop where
  regular : regularSeq τ e Y
  limited : ∃ K > (0:ℝ), ∀ᶠ i in atTop, rms2 (e i) (τ/e i) (ω₀ i) (Y i) ≤ K

lemma rms2_nn (he : 0 < ε) (ht : 0 < τ) (hc : 0 < c) (hR : Majorant (τ/ε) R) :
    0 ≤ rms2 ε (τ/ε) c R :=
  mul_nonneg (inv_pos.mpr hc).le (mass_nn he.le (div_pos ht he).le (sq_major hR))

lemma rms2_sum (he : 0 < ε) (ht : 0 < τ) (hc : 0 < c)
    (hR : Majorant (τ/ε) R) (hS : Majorant (τ/ε) S) :
    rms2 ε (τ/ε) c (fun t => R t + S t) ≤ 2 * (rms2 ε (τ/ε) c R + rms2 ε (τ/ε) c S) := by
  have ht' := (div_pos ht he).le
  have h₁ := sq_major hR
  have h₂ := sq_major hS
  have hh := mass_mono he.le ht' (sq_major (hR.plus hS))
    ((h₁.plus h₂).left (by norm_num : (0:ℝ) ≤ 2)) (fun t _ => by
      nlinarith only [sq_nonneg (R t - S t)])
  rw [mass_left,mass_add _ ht' h₁ h₂] at hh
  exact (mul_le_mul_of_nonneg_left hh (inv_pos.mpr hc).le).trans_eq (by unfold rms2; ring)

lemma rms2_mul (ε T c K : ℝ) (R : ℝ → ℝ) :
    rms2 ε T c (fun t => K * R t) = K^2 * rms2 ε T c R := by
  simp only [rms2,mul_pow,mass_left]
  ring

lemma Vanishing.add (H : Vanishing τ e ω₀ Y₁) (G : Vanishing τ e ω₀ Y₂) (S : ScaleAt τ e ω₀) :
    Vanishing τ e ω₀ (fun i t => Y₁ i t + Y₂ i t) := by
  have hr : regularSeq τ e (fun i t => Y₁ i t + Y₂ i t) :=
    (H.regular.and G.regular).mono fun _ hi => hi.1.plus hi.2
  have ht := (H.small.add G.small).const_mul 2
  rw [add_zero,mul_zero] at ht
  refine ⟨hr,squeeze_zero' ?_ ?_ ht⟩
  · exact (S.ready.and hr).mono fun _ hi => rms2_nn hi.1.1 S.pos hi.1.2 hi.2
  filter_upwards [S.ready,H.regular,G.regular] with i hi h₁ h₂
  exact rms2_sum hi.1 S.pos hi.2 h₁ h₂

lemma Vanishing.mul (H : Vanishing τ e ω₀ Y₁) (hC : 0 ≤ C) :
    Vanishing τ e ω₀ (fun i t => C * Y₁ i t) := by
  have ht := H.small.const_mul (C^2)
  rw [mul_zero] at ht
  exact ⟨H.regular.mono fun _ hi => hi.left hC,ht.congr' (Eventually.of_forall fun _ =>
    (rms2_mul _ _ _ _ _).symm)⟩

lemma Vanishing.bounded (H : Vanishing τ e ω₀ Y₁) : BoundedSq τ e ω₀ Y₁ :=
  ⟨H.regular,1,one_pos,(H.small.eventually (gt_mem_nhds one_pos)).mono fun _ hi => hi.le⟩

end FoldExit.Defect
