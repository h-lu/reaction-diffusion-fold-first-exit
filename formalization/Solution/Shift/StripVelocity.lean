module

public import Solution.Shift.PairedClocks
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Mean speed at positive slow times in the initial strip -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Shift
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
open FoldExit.RegularArc
variable {ρ' τ' : ℝ} {R₁ : Linearized W (down p x.2)}

def lagCost (h : Setup ip B m E b θ I) (a : ℝ) :=
  (Real.sqrt B.b*a)⁻¹*(B.ρ/4)+h.S.W

lemma lag_bound (P : Visit h a ε r t) (ha : 0 < a) (ht : ε*t ≤ B.b/2) :
    ‖r.u t-(chart ip).lower (r.v t)‖ ≤ lagCost h a*ε := by
  obtain ⟨_,Q⟩ := P.equation
  have := Q.hρ
  have hh := mul_le_mul_of_nonneg_right (exponential_entry Q.hb.1 ha P.param.1 P.late)
    (show 0 ≤ B.ρ/4 by positivity)
  unfold lagCost
  linarith only [hh,(Q.strip P.clock ht).2.2.1]

lemma strip_root (h : Setup ip B m E b θ I) (a : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {r t}, Visit h a ε r t → ε*t ≤ B.b/2 →
      RootField ip 0 (r.v t) := by
  obtain ⟨δ,hδ⟩ := segment_radius h.D
  have hb := h.H.hb.1
  have he := div_pos (mul_pos hδ.pos hb) h.S.hV
  filter_upwards [Ioo_mem_nhdsGT he] with ε hi r t P ht
  obtain ⟨_,Q⟩ := P.equation
  have hs : ε*t ∈ Icc 0 (B.b/2) := ⟨mul_nonneg hi.1.le P.clock.1,ht⟩
  obtain ⟨hon,hH,_⟩ := Q.red.strip _ hs
  have hw := Q.red.path _ ⟨hs.1,ht.trans (by linarith only [Q.red.lo,hb])⟩
  have hv := (Q.stopped.small _ P.clock).2.trans_le h.S.hRD
  have hd := (Q.strip P.clock ht).2.2.2.trans ((lt_div_iff₀' h.S.hV).mp hi.2).le
  obtain ⟨hl,_,hL⟩ := perturbed_lower ip 0 hb (Q.hb.2.le.trans ip.rp.hb_max_one)
    (proj_zero _) (hv.trans_le h.D.hinc) hδ.height hδ.mean hd hon
    (by linarith only [hH,hb]) hw.2
  exact ⟨hl,hv.trans_le h.D.hinc,h.D.graph 0 hL hv⟩

def stripRate (h : Setup ip B m E b θ I) (a : ℝ) := ip.C_Fe+ip.L_F_e*lagCost h a

lemma rate_pos (h : Setup ip B m E b θ I) (ha : 0 < a) : 0 < stripRate h a := by
  have := h.H.hb.1
  have := h.H.hρ
  have := h.S.hW
  have := ip.hC_Fe_pos
  have := one_pos.trans_le ip.hL_F_e_ge
  unfold stripRate lagCost
  positivity

lemma mean_rate (P : Visit h a ε r t) (ha : 0 < a) (ht : ε*t ≤ B.b/2)
    (hv : RootField ip 0 (r.v t)) :
    |avg (F p 0 ε (r.u t) (r.v t))| ≤ stripRate h a*ε := by
  obtain ⟨_,Q⟩ := P.equation
  let v := r.v t
  let u := (chart ip).lower v
  have hh : avg (F p 0 0 u v) = 0 := hv.lower.2.2.1
  have he : ε ∈ Icc 0 ip.e_safe := ⟨P.param.1.le,Q.he.2.le.trans h.S.hsafe⟩
  have hu := (Q.small_fields _ P.clock).1
  have hb := ip.hF_lip 0 ε he _ _ _ _ hu hv.small hv.graph hv.small
  rw [sub_self,norm_zero,max_eq_left (norm_nonneg _)] at hb
  have hi := ip.hF_e_lip 0 ε he _ _ hv.graph hv.small
  have h₁ := hb.trans (mul_le_mul_of_nonneg_left (lag_bound P ha ht)
    (zero_le_one.trans ip.hL_F_e_ge))
  have heq : avg (F p 0 ε (r.u t) (r.v t)) =
      avg (F p 0 ε (r.u t) v-F p 0 0 u v) := by
    change avg (F p 0 ε (r.u t) v) = avg (F p 0 ε (r.u t) v) - avg (F p 0 0 u v)
    rw [hh,sub_zero]
  rw [heq,stripRate]
  refine (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) _ 0).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ (F p 0 ε u v) _).trans
      ((add_le_add h₁ hi).trans_eq (by ring)))

end FoldExit.Shift
