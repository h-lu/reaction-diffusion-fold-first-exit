module

public import Solution.Phase.IncomingLimit

public section

/-! # Mean and slow state on the entire compact Airy interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Phase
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

lemma compact_args (J : Upper.Context h) (hM : 1 ≤ M) (hρ : ρ ∈ Ioc (0:ℝ) 1) :
    ∃ D : ℝ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ ball p B,
      let z := contact p 0 m x
      ∀ t ∈ Icc (cutAt z ε M) (edge ip z ε ρ),
      ‖argsAt (m.run 0 ε x) t - (critical (chart ip) z,z.v)‖ ≤ D*η ε := by
  let Q := J.box
  obtain ⟨K,hk,C,_,hb⟩ := Q.arrival h.hh J.space J.op
  obtain ⟨L,_,ha⟩ := compact_profile K C M hρ.1
  refine ⟨max (L+compactSize K L) (Inner.slowSize Q.layer.S Q.layer.J B.ρ Q.M J.op),?_⟩
  filter_upwards [hb,compact_range K C M hρ.1] with ε hf hj x hx z t ht
  obtain ⟨y,T,w,hw,_⟩ := Q.layer.correction 0 hx
  have f := hf 0 x hx y T w hw
  let q := ScalarData.ofContact ip.rp.fc 0 z w
  have hq : q.bounded K := f.estimates.coeff
  have hp : 0 < pole ip 0 z := hq.delay
  have hl : -M ≤ pole ip 0 z-ρ := by linarith only [hp,hρ.2,hM]
  obtain ⟨s,hs,rfl⟩ := fast_interval z f.he.1 hl ht
  obtain ⟨hi,_,hm,_⟩ := compact_mean f hj (ha q hq f.control s hs) hs
  rw [Prod.norm_def,max_mul_of_nonneg _ _ (eta_positive f.he.1).le]
  refine max_le_max hm ((f.slow_bound hi).trans ?_)
  have hn : 0 ≤ Inner.slowSize Q.layer.S Q.layer.J B.ρ Q.M J.op := by
    unfold Inner.slowSize
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (trackBound_pos _ _ _).le)
      f.uniform.pos.le) (mul_nonneg (by norm_num) (actualRate_pos J.op f.hb.1).le)
  rw [f.powers.eta]
  exact mul_le_mul_of_nonneg_left (f.powers.order (by decide)) hn

lemma at_fold (h : Setup ip B m E b θ I) (hx : x ∈ ball p B) :
    let z := contact p 0 m x
    reducedArgs ip z z.T = (critical (chart ip) z,z.v) := by
  intro z
  have hz := (input_red h.H 0 hx).red
  have hv := hz.2.2.1 _ (right_mem_Icc.mpr hz.1.le)
  exact Prod.ext (hv.2.2.2.2.2.1 hz.2.2.2.2.2.1) rfl

lemma inner_args (P : Travel d x τ ρ A M K e g ξ qs) (J : Upper.Context h)
    (hN : Tendsto N l atTop)
    (hb : ∀ᶠ i in l, uT i ∈ Icc (cutAt (contact p 0 m x) (e (N i)) M)
      (last ip m x e ρ (N i))) :
    Tendsto (fun i => refArgs m x e (N i) (uT i)) l
      (𝓝 (reducedArgs ip (contact p 0 m x) (contact p 0 m x).T)) := by
  obtain ⟨D,hD⟩ := compact_args J P.large P.phase
  have hg := ((eta_at_zero.comp P.fine.eps).comp hN).const_mul D
  rw [mul_zero] at hg
  rw [at_fold h P.base]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg)
  filter_upwards [hN.eventually (P.fine.eps.eventually hD),hb] with _ hi ht
  exact hi x P.base _ ht

end FoldExit.Phase
