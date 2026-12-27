module

public import Solution.RegularArc.SurfaceSecant

@[expose] public section

/-! # Pointwise consistency with the linearized reduced source on the attracting branch -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.RegularArc
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
open FoldExit.Tails FoldExit.LocalFlow FoldExit.Dual FoldExit.Recovery
open FoldExit.Transport MeasureTheory
variable {p : Model} {B : Box} {m : Family} {x y : Input}
  {i j k n : ℕ} {a t s c C K E b θ ε L A M T D γ σ δ Y R : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {J : Upper.Context h} {r q : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
open FoldExit.Span
variable {B₀ : Bounds h a}
variable {α β : ℝ → ℝ}
variable {F₀ W₀ D₀ Z : ℝ} {z₀ : Contact}
variable {d : FactorsX B₀}
open FoldExit.Crossing FoldExit.AiryPole FoldExit.AiryAsymp
variable {τ ρ : ℝ} {e g ξ χ : ℕ → ℝ} {qs : ℕ → Run}
variable {ι : Type} {l : Filter ι} {S : ℝ} {hs : τ < S}
variable {N : ι → ℕ} {uT : ι → ℝ}
open FoldExit.Sensitivity
variable {W : Sensitivity.Domain ip B m} {y₀ : ℝ × X}
open FoldExit.Phase
variable {hS : S ∈ Ioo τ (contact p 0 m x).T}

abbrev joinedInput (ε : ℝ) (r : Run) (t : ℝ) : JointDomain := (ε,r.u t,r.v t)

lemma slow_derivative (B₀ : Bounds h a) (hv : RootField ip 0 v)
    (hh : 0 < (chart ip).height v) (u : X) :
    fderiv ℝ (reaction ip) v u =
      fderiv ℝ (jointSlow p 0) (0,(chart ip).lower v,v)
        (0,fderiv ℝ (chart ip).lower v u,u) := by
  have hd := (lower_derivative B₀ hv hh).differentiableAt.hasFDerivAt
  have hr := (slow_strict B₀.op hv.graph hv.small).hasFDerivAt.comp (g:=jointSlow p 0)
    (f:=fun y : X => ((0:ℝ),(chart ip).lower y,y)) v
    ((hasFDerivAt_const (0:ℝ) v).prodMk (hd.prodMk (hasFDerivAt_id v)))
  exact DFunLike.congr_fun hr.fderiv u

lemma joined_limit (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    Tendsto (fun i => joinedInput (e i) (reference m x e i) (S/e i)) atTop
      (𝓝 ((0:ℝ),(chart ip).lower (sample p m x S),sample p m x S)) := by
  have ht := P.time.1.trans hS.1
  obtain ⟨_,hv,hu⟩ := interior_live h.H P.base (n:=0) ⟨ht.le,hS.2⟩
  exact (P.fine.eps.mono_right nhdsWithin_le_nhds).prodMk_nhds
    (((hu ht).comp P.fine.eps).prodMk_nhds (hv.comp P.fine.eps))

lemma joint_direction (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    Tendsto (fun i => (g i)⁻¹ • (joinedInput (e i) (qs i) (S/e i+ξ i) -
      joinedInput (e i) (reference m x e i) (S/e i)) -
      (0,fderiv ℝ (chart ip).lower (sample p m x S) (regV m x e g ξ qs S i),
        regV m x e g ξ qs S i)) atTop (𝓝 0) := by
  have hh := (tendsto_const_nhds (x:=(0:ℝ))).prodMk_nhds
    ((regular_fast P hS).prodMk_nhds (tendsto_const_nhds (x:=(0:X))))
  simpa only [joinedInput,Prod.mk_sub_mk,Prod.smul_mk,sub_self,smul_zero,regU,normU,ux,
    regV,normV,vx,Prod.mk_zero_zero] using hh

def sourceDefect (ip : IncomingParams p) (m : Family) (x : Input) (e g ξ : ℕ → ℝ)
    (qs : ℕ → Run) (i : ℕ) (S : ℝ) :=
  (g i)⁻¹ • gx p (e i) (reference m x e i) (qs i) (ξ i) (S/e i) -
    coefficient ip (contact p 0 m x) S (regV m x e g ξ qs S i)

theorem regular_source (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    Tendsto (fun i => sourceDefect ip m x e g ξ qs i S) atTop (𝓝 0) := by
  obtain ⟨hv,hh⟩ := reg_point P hS
  obtain ⟨C,hC,hb⟩ := reg_bound P hS
  have h₁ : ∀ᶠ i in atTop, ‖joinedInput (e i) (qs i) (S/e i+ξ i) -
      joinedInput (e i) (reference m x e i) (S/e i)‖ ≤ C*g i := by
    filter_upwards [hb,P.fine.pos] with i hi he
    simp only [joinedInput,Prod.mk_sub_mk,Prod.norm_def,sub_self,norm_zero]
    exact max_le (mul_pos hC he).le (max_le hi.1 hi.2)
  have hz := moving_secants (slow_strict B₀.op hv.graph hv.small) P.fine.limit P.fine.pos
    (joined_limit P hS) hC h₁ (joint_direction P hS)
  exact hz.congr' (Eventually.of_forall fun i => by
    change _ = _ - fderiv ℝ (reaction ip) (sample p m x S) _
    rw [slow_derivative B₀ hv hh]
    rfl)

end FoldExit.RegularArc
