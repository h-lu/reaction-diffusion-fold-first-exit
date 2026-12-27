module

public import Solution.RegularArc.LowDifferential

@[expose] public section

/-! # The scalar rate relative to the equilibrium variation at a frozen slow time -/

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

abbrev sample (p : Model) (m : Family) (x : Input) (S : ℝ) := (contact p 0 m x).path S

def coord (m : Family) (x : Input) (e g ξ : ℕ → ℝ) (qs : ℕ → Run) (i : ℕ) (t : ℝ) :=
  (regA m x e g ξ qs i t,normV m x e g ξ qs i t)
def frozenA (ip : IncomingParams p) (m : Family) (x : Input) (e g ξ : ℕ → ℝ)
    (qs : ℕ → Run) (S : ℝ) (i : ℕ) := lowD ip (sample p m x S) (regV m x e g ξ qs S i)

lemma reg_point (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    RootField ip 0 (sample p m x S) ∧ 0 < (chart ip).height (sample p m x S) := by
  have hv := input_red h.H 0 P.base
  have ht : S ∈ Ico 0 (contact p 0 m x).T := ⟨P.time.1.le.trans hS.1.le,hS.2⟩
  exact ⟨hv.field _ (Ico_subset_Icc_self ht),hv.red.2.2.2.2.1 _ ht⟩

lemma split_jet (j : VelocityBounds ip.rp.fc C) (hy : y₀ ∈ Inner.domain ip.rp.fc.fb.gp)
    (a : ℝ) (v : X) :
    fderiv ℝ (flux ip) y₀ (a,v) =
      slope ip y₀.1 y₀.2*a+fderiv ℝ (flux ip) y₀ (0,v) := by
  obtain ⟨t,w⟩ := y₀
  rw [show (a,v) = a • ((1:ℝ),(0:X))+(0,v) by simp,map_add,map_smul,smul_eq_mul,
    mul_comm a,slope_eq j hy]

lemma frozen_jet (P : Travel d x τ ρ A M K e g ξ qs)
    (hS : S ∈ Ioo τ (contact p 0 m x).T) :
    Tendsto (fun u : Moment =>
      fderiv ℝ (flux ip) (refArgs m x e u.1 u.2) (coord m x e g ξ qs u.1 u.2) -
      lowJet ip (sample p m x S) (regA m x e g ξ qs u.1 u.2,regV m x e g ξ qs S u.1))
      (regularBand hS.1 e) (𝓝 0) := by
  have hN := band_index hS.1 e (fun i => S/e i)
  have hp := (reg_point P hS).1
  have hj := flux_cont B₀.rates (in_domain ip hp.mean hp.small)
  obtain ⟨C,_,hb⟩ := regular_fields P hS
  refine eval_gap (C:=C) (hj.tendsto.comp (fixed_args P hS)) ?_ ?_
  · filter_upwards [hN.eventually hb,band_range hS.1 e (fun i => S/e i)] with u hi ht
    rw [Prod.norm_def]
    exact max_le (hi _ ht).1 (hi _ ht).2.2
  simpa only [coord,Prod.mk_sub_mk,sub_self,Prod.mk_zero_zero] using
    (tendsto_const_nhds (x:=(0:ℝ))).prodMk_nhds (slow_flat P hS)

end FoldExit.RegularArc
