module

public import Solution.Inner.SlowInterval

@[expose] public section

/-! # Rescaling a differentiable error majorant -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp

def lifted (z : Contact) (e : ℝ) (g : ℝ → ℝ) (θ : ℝ) := e*g (indexAt z e θ)

lemma lifted_deriv {g : ℝ → ℝ} (z : Contact) (he : 0 < e)
    (hg : HasDerivAt g b (indexAt z e θ)) :
    HasDerivAt (lifted z e g) (η e*b) θ := by
  have h₁ := ((hasDerivAt_id' θ).sub_const z.T).div_const (η e ^ 2)
  have h₂ := (hg.comp θ h₁).const_mul e
  refine h₂.congr_deriv ?_
  have hp := eta_positive he
  field_simp
  linear_combination -b * eta_cube he

lemma lifted_bound {g : ℝ → ℝ} {L T U : ℝ} (he : 0 < e)
    (h₁ : T ≤ L+U+(lifted z e g (slowTime z e t)-lifted z e g (slowTime z e s)))
    (h₂ : U ≤ e*(K*a^9)) : T/e ≤ L/e+K*a^9+(g t-g s) := by
  rw [lifted,lifted,index_slowTime z he,index_slowTime z he] at h₁
  rw [div_le_iff₀ he,add_mul,add_mul,div_mul_cancel₀ _ he.ne']
  linarith only [h₁,h₂]

lemma HeatBounds.force {F G ψ : X} (h : HeatBounds p z ψ w a C) (u : Scale e a)
    (hd : d ∈ Icc (0:ℝ) (2*a^60)) (hs : |s| ≤ (a^17)⁻¹)
    (hf : 2*(C*a^45)+‖F-G-(η e*s) • ψ‖ ≤ K) :
    ‖heat p d (z.V-G+F) - (z.V+(η e*s) • ψ)‖ ≤ K := by
  rw [two_mul] at hf
  exact (heat_force hd.1 (h.field d hd) (h.rate u hd hs) le_rfl).trans hf

end FoldExit.Inner
