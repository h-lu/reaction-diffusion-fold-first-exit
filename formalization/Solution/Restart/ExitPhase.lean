module

public import Solution.Restart.PoleConvergence

@[expose] public section

/-! # Remaining time at the nominal delay for all physical runs -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Restart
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
variable {ys : ℕ → Input}
open FoldExit.Shift

def poleGap (ip : IncomingParams p) (m : Family) (x : Input) (ε : ℝ) :=
  η ε*((m.run 0 ε x).t-edge ip (contact p 0 m x) ε 0)

lemma uniform_gap (J : Upper.Context h) :
    ∃ K ≥ (1:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ ball p B,
      |poleGap ip m x ε| ≤ 32*K*unitOf ε^16 := by
  obtain ⟨K,hK,C,_,L,_,R,_,U,_,hf⟩ := J.box.flights h.hh J.space J.op
  refine ⟨K,hK,?_⟩
  filter_upwards [hf] with ε hi x hx
  obtain ⟨y,T,w,hw,_⟩ := J.box.layer.correction 0 hx
  have f := hi 0 x hx y T w hw
  let z := contact p 0 m x
  let r := m.run 0 ε x
  let a := unitOf ε
  let q := ScalarData.ofContact ip.rp.fc 0 z w
  have he := f.he.1
  have hp := eta_positive he
  have ha : 0 < a := f.powers.pos
  have h₁ : η ε*(r.t-cutTime q z ε a) ≤ 32*K*a^16 := by
    refine (mul_le_mul_of_nonneg_left (f.elapsed f.terminal f.reached.le) hp.le).trans_eq ?_
    rw [f.powers.eta,show (32:ℕ) = 16+16 from rfl,pow_add,
      mul_assoc,mul_div_cancel₀ _ (by positivity),mul_comm]
  have h₂ : 0 ≤ η ε*(r.t-cutTime q z ε a) := mul_nonneg hp.le (sub_nonneg.mpr f.reached.le)
  have h₃ : η ε*(edge ip z ε 0-cutTime q z ε a) = a^16 := by
    rw [edge,sub_zero,cutTime,fast_span z he]
    exact sub_sub_cancel q.pole _
  change |η ε*(r.t-edge ip z ε 0)| ≤ 32*K*a^16
  have hh := pow_nonneg ha.le 16
  rw [abs_le]
  constructor
  · linarith only [h₂,h₃,hh,mul_le_mul_of_nonneg_right hK hh]
  linarith only [h₁,h₃,hh]

lemma gap_limit (J : Upper.Context h) (hf : Fine e g) (hy : ∀ᶠ i in atTop, ys i ∈ ball p B) :
    Tendsto (fun i => poleGap ip m (ys i) (e i)) atTop (𝓝 0) := by
  obtain ⟨K,hK,hh⟩ := uniform_gap J
  have ht := ((unit_tendsto.comp hf.eps).pow 16).const_mul (32*K)
  simp only [Function.comp_def,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    mul_zero] at ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [hy,hf.eps.eventually hh] with i hi hj
  rw [Real.norm_eq_abs]
  exact hj _ hi

end FoldExit.Restart
