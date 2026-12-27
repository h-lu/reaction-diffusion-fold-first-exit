module

public import Solution.Kick.SlowTrial

public section

/-! # Closure of the comparison inequalities on the short slow interval -/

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

lemma Trial.linked (D : Trial p ε T w) (hp : quadraticModel p) (J : Upper.Context h)
    (hτ : τ ∈ Ioc 0 J.box.layer.scale.d) (P : Perturbation h x y ε T false H n 1 α)
    (hT : T ≤ τ/ε) (ha : 0 < α) (hm : uniformMatrix h x (H+5) L)
    (hσ : σ = Separation.mass p H n α) :
    Linked p (H+5) ε T (dissipation p B.b) L (-D.ξ 0)
      (D.errU m x y σ) (D.errV m x y σ) (D.errF m x y σ) (D.forcingError m x y σ)
      (fun s => transitory ip m x τ n ε α w s + mass ε T (D.forcingError m x y σ)) := by
  subst σ
  have hn : 0 < n := by have := P.large.two; omega
  have hs := mass_pos ip.rp.fc.fb.hL hn ha H
  have hf := D.majorant P.toMotion hs
  refine ⟨P.param.1,D.contV P.toMotion _,hf,(transient_majorant ip hn ha T).plus
    ⟨continuousOn_const,fun _ _ => mass_nn P.param.1.le P.time hf⟩,
    D.driven hp P hm (by omega) hs,?_⟩
  intro t ht
  rw [D.slow_eq P.toMotion hs ht,map_add]
  apply (norm_add_le _ _).trans
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),add_right_comm,add_assoc]
  have hb := mul_le_mul_of_nonneg_left (free_impulse J hτ P hT ha ht w) (inv_pos.mpr hs).le
  rw [inv_mul_cancel_left₀ hs.ne'] at hb
  exact add_le_add hb (D.advance_bound hp P hm (by omega) hs ht)

end FoldExit.Kick
