module

public import Solution.Crossing.CommonPhase

@[expose] public section

/-! # Uniform smallness of the scalar derivative up to the selected Airy time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Crossing
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Transport.Paths h l e σ}
open FoldExit.Transport FoldExit.AiryPole FoldExit.AiryAsymp
variable {G₀ : SpatialWindow ip} {a U D₁ δ ξ τ : ℝ} {q : ScalarData} {g : Chart}
variable {Q : PassageBox ip B m E}
variable {N₀ R₀ : ℝ}

def compactCost (S : StripData ip D B.b) (J : LagRates) (H : OperatorWindow ip)
    (K L M A : ℝ) := A * max (L+compactSize K L) (Inner.slowSize S J B.ρ M H)

lemma slope_at_time (f : Arrival S J q₀ 0 e x z r G₀ H a M w K C)
    (j : CompactRange e a K C R δ)
    (hf : Profile (ScalarData.ofContact ip.rp.fc 0 z w) s L)
    (hs : s ∈ Icc (-R) (pole ip 0 z-δ)) (hA : VelocityBounds ip.rp.fc A) :
    let t := fastTime z e s
    slope ip (avg (r.u t)) (r.v t) ≤ compactCost S J H K L M A*η e := by
  intro t
  obtain ⟨hi,_,hm,_⟩ := compact_mean f j hf hs
  have hz := (entry_domain f.toEntry (f.physical hi)).1
  have hd := slope_change hA hz f.point.inside
  have h₀ : slope ip (critical (chart ip) z) z.v = 0 := f.point.tangent
  rw [h₀,sub_zero] at hd
  refine ((le_abs_self _).trans hd).trans ?_
  rw [compactCost,mul_assoc,max_mul_of_nonneg _ _ (eta_positive f.he.1).le]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hA.one)
  rw [Prod.norm_def]
  refine max_le_max hm ((f.slow_bound hi).trans ?_)
  have hn : 0 ≤ Inner.slowSize S J B.ρ M H := by
    unfold Inner.slowSize
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (trackBound_pos _ _ _).le)
      f.uniform.pos.le) (mul_nonneg (by norm_num) (actualRate_pos H f.hb.1).le)
  rw [f.powers.eta]
  exact mul_le_mul_of_nonneg_left (f.powers.order (by decide)) hn

def compactSlopes (ip : IncomingParams p) (B : Box) (m : Family) (e R δ A : ℝ) :=
  ∀ x ∈ ball p B,
    let z := contact p 0 m x
    let r := m.run 0 e x
    pole ip 0 z ∈ Ioc 0 radius ∧ ∀ s ∈ Icc (-R) (pole ip 0 z-δ),
      let t := fastTime z e s
      slope ip (avg (r.u t)) (r.v t) ≤ A*η e

lemma compact_slopes (Q : PassageBox ip B m E) (hh : 1 ≤ p.h)
    (G₀ : SpatialWindow ip) (H : OperatorWindow ip) (R : ℝ) (hδ : 0 < δ) :
    ∃ A > (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), compactSlopes ip B m e R δ A := by
  obtain ⟨K,hk,C,_,hb⟩ := Q.arrival hh G₀ H
  obtain ⟨L,hl,ha⟩ := compact_profile K C R hδ
  have hp := zero_lt_one.trans_le hl
  have hu := compactSize_pos (zero_lt_one.trans_le hk) hp
  refine ⟨compactCost Q.layer.S Q.layer.J H K L Q.M Q.C,
    mul_pos (zero_lt_one.trans_le Q.speed.one)
      ((add_pos hp hu).trans_le (le_max_left _ _)),?_⟩
  filter_upwards [hb,compact_range K C R hδ] with e hf hj x hx
  obtain ⟨y,T,w,hw,_⟩ := Q.layer.correction 0 hx
  have f := hf 0 x hx y T w hw
  let q := ScalarData.ofContact ip.rp.fc 0 (contact p 0 m x) w
  have hq : q.bounded K := f.estimates.coeff
  refine ⟨⟨hq.delay,show q.pole ≤ radius by linarith only [pole_radius hq]⟩,?_⟩
  intro s hs
  exact slope_at_time f hj (ha q hq f.control s hs) hs Q.speed

end FoldExit.Crossing
