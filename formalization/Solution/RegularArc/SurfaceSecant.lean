module

public import Solution.RegularArc.MovingSecants

@[expose] public section

/-! # Recovery of the entire fast variation from the two graph arguments -/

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

lemma surface_strict (B₀ : Bounds h a) (hv : RootField ip 0 v) :
    HasStrictFDerivAt (surface (chart ip))
      (fderiv ℝ (surface (chart ip)) ((chart ip).low v,v)) ((chart ip).low v,v) :=
  (B₀.surface.point 0 _ (hist_mem.mp (domain_hist (in_domain ip hv.mean hv.small)))).smooth
    |>.hasStrictFDerivAt_fderiv (by norm_num)

lemma lower_derivative (B₀ : Bounds h a) (hv : RootField ip 0 v)
    (hh : 0 < (chart ip).height v) :
    HasFDerivAt (chart ip).lower
      ((fderiv ℝ (surface (chart ip)) ((chart ip).low v,v)).comp
        ((lowD ip v).prod (ContinuousLinearMap.id ℝ X))) v :=
  (surface_strict B₀ hv).hasFDerivAt.comp (f:=fun y : X => ((chart ip).low y,y))
    (g:=surface (chart ip)) v ((low_differential hv hh).prodMk (hasFDerivAt_id v))

def syncArgs (qs : ℕ → Run) (e ξ : ℕ → ℝ) (S : ℝ) (i : ℕ) :=
  argsAt (qs i) (S/e i+ξ i)

def baseArgs (m : Family) (x : Input) (e : ℕ → ℝ) (S : ℝ) (i : ℕ) :=
  refArgs m x e i (S/e i)

lemma coord_limit (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    Tendsto (fun i => (g i)⁻¹ • (syncArgs qs e ξ S i-baseArgs m x e S i)-
      (frozenA ip m x e g ξ qs S i,regV m x e g ξ qs S i)) atTop (𝓝 0) := by
  have hc := (regular_mean P hS).prodMk_nhds (tendsto_const_nhds (x:=(0:X)))
  simpa only [syncArgs,baseArgs,argsAt,refArgs,Prod.mk_sub_mk,Prod.smul_mk,regV,normV,vx,
    sub_self,mismatch,regA,scalar,ax,smul_eq_mul,Prod.mk_zero_zero] using hc

lemma reg_bound (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop,
      ‖ux (reference m x e i) (qs i) (ξ i) (S/e i)‖ ≤ C*g i ∧
      ‖vx (reference m x e i) (qs i) (ξ i) (S/e i)‖ ≤ C*g i := by
  obtain ⟨C,hC,hb⟩ := regular_history P hS
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,P.fine.positive] with i hi he
  exact hi.2 _ (right_mem_Icc.mpr (div_le_div_of_nonneg_right hS.1.le he.le))

lemma reg_surface (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    Tendsto (fun i => (g i)⁻¹ • (surface (chart ip) (syncArgs qs e ξ S i) -
      surface (chart ip) (baseArgs m x e S i)) -
        fderiv ℝ (chart ip).lower (sample p m x S) (regV m x e g ξ qs S i))
      atTop (𝓝 0) := by
  obtain ⟨hv,hh⟩ := reg_point P hS
  have hc : Tendsto (baseArgs m x e S) atTop
      (𝓝 (reducedArgs ip (contact p 0 m x) S)) :=
    pre_args (N:=id) (uT:=fun i => S/e i) P tendsto_id
      ⟨P.time.1.le.trans hS.1.le,hS.2.le⟩ (fixed_time P.fine S) (P.pre (Ioo_subset_Ico_self hS))
  obtain ⟨C,hC,hb⟩ := reg_bound P hS
  have h₀ : ∀ᶠ i in atTop, ‖syncArgs qs e ξ S i-baseArgs m x e S i‖ ≤ C*g i :=
    hb.mono fun _ hi => base_dist hi.1 hi.2
  simp only [(lower_derivative B₀ hv hh).fderiv]
  exact moving_secants (surface_strict B₀ hv) P.fine.limit P.fine.pos hc hC h₀ (coord_limit P hS)

theorem regular_fast (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    Tendsto (fun i => regU m x e g ξ qs S i -
      fderiv ℝ (chart ip).lower (sample p m x S) (regV m x e g ξ qs S i)) atTop (𝓝 0) := by
  have hh := (regular_normal P hS).add (reg_surface P hS)
  rw [zero_add] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  unfold residualX remPath Transport.residual refU regU normU ux syncArgs baseArgs
    refArgs argsAt surface
  rw [sub_sub_sub_comm,smul_sub,sub_add_sub_cancel]

end FoldExit.RegularArc
