module

public import Solution.Kick.AdvanceLinear

public section

/-! # The slow error after removing the leading pulse -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Kick
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Packets
open FoldExit.Separation hiding mass
open FoldExit.Convolution FoldExit.LocalFlow FoldExit.Dual FoldExit.Leakage
open FoldExit.Tails MeasureTheory
variable {γ L A M T D : ℝ} {r₁ r₂ : Run} {u₀ v₀ : X} {U V f g₁ : ℝ → X}
  {P R Y Z : ℝ → ℝ} {J : Upper.Context h}
open FoldExit.Homogeneous
open FoldExit.Injection
variable {u' v' z z' ξ η : X} {u₁ v₁ : ℝ → X} {N₀ : ℕ} {τ : ℝ}
variable {D₀ : ℝ} {F₁ G₁ F₂ G₂ : ℝ → ℝ} {a₁ b₁ : ℝ → X} {y₀ : X}
open FoldExit.Impulse
open FoldExit.Deep FoldExit.SmoothInput
variable {σ : ℝ} {X₁ X₂ : ℝ → X}

lemma Trial.slow_eq (D : Trial p ε T w) (P : Motion h x y ε T) (hs : 0 < σ)
    (ht : t ∈ Icc 0 T) :
    D.errV m x y σ t = σ⁻¹ • (freeV p x y ε t + advance p ε (mainSource p m x y ε) t -
      σ • heat p (ε*t) w) + advance p ε (D.errG m x y σ) t := by
  have he := P.param.1.le
  unfold errV errG
  rw [slow_actual P ht, D.slow _ ht, advance_sub p he ht
    (f := fun r => σ⁻¹ • (dg p m x y ε r - mainSource p m x y ε r))
    (((slow_source_cont P).sub (main_cont P)).const_smul σ⁻¹) D.contG,
    advance_smul p he ht.1, advance_sub p he ht (slow_source_cont P) (main_cont P),
    smul_sub, inv_smul_smul₀ hs.ne', smul_sub, smul_add, smul_add]
  abel

lemma Trial.advance_bound (D : Trial p ε T w) (hp : quadraticModel p)
    (P : Perturbation h x y ε T false H n j α) (hm : uniformMatrix h x k L)
    (hk : 2 ≤ k) (hs : 0 < σ) (ht : t ∈ Icc 0 T) :
    ‖lower p k (advance p ε (D.errG m x y σ) t)‖ ≤
      L * sizeSum p k ε T (D.errU m x y σ) (D.errV m x y σ) + mass ε T (D.forcingError m x y σ) := by
  have hd := D.driven hp P hm hk hs
  have hu := majorant_norm hd.fast.2.1 p k
  have hv := majorant_norm (D.contV P.toMotion σ) p k
  have hz := (hu.plus hv).left (zero_le_one.trans hm.1)
  have hf := D.majorant P.toMotion hs
  refine (advance_le P.param.1.le ht (D.contGerr hp P.toMotion σ) (hz.plus hf)
    (fun s hs' => D.boundG hp P.toMotion hm hk hs ⟨hs'.1,hs'.2.trans ht.2⟩)).trans_eq ?_
  rw [mass_add _ P.time hz hf, mass_left, mass_add _ P.time hu hv]
  rfl

end FoldExit.Kick
