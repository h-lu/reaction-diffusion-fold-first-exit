module

public import Solution.Injection.ResidualGain

@[expose] public section

/-! # Uniform control of both residuals for a two-mode perturbation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Injection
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

structure Perturbation (h : Setup ip B m E b θ I) (x y : Input) (ε T : ℝ) (fast : Bool)
    (H n j : ℕ) (α : ℝ) : Prop extends Motion h x y ε T where
  input : y = addPair p fast H n j α x
  large : Large p n
  amp : 0 ≤ α

lemma duration_decay (hn : Large p n) (fast : Bool) (he : ε ∈ Ioc 0 1) :
    duration p n fast ε ≤ 2/Real.sqrt (q p n) := by
  have hm := one_pos.trans_le hn.full
  have hd : duration p n fast ε ≤ 1/μ p n := by
    cases fast
    · exact le_rfl
    exact div_le_div_of_nonneg_right he.2 hm.le
  refine hd.trans (hn.inv.trans ?_)
  rw [gap,← div_eq_mul_inv]
  have hq := q_ge_one p n
  apply div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (q_pos p n))
  exact Real.sqrt_le_iff.mpr ⟨(q_pos _ _).le,by nlinarith only [hq]⟩

lemma height_nn (p : Model) (H n : ℕ) (ha : 0 ≤ α) : 0 ≤ height p H n α :=
  div_nonneg ha (Real.sqrt_nonneg _)

def waveSize (p : Model) (H n k : ℕ) (α : ℝ) :=
  2*height p H n α / Real.sqrt (q p n ^ k)

lemma waveSize_nn (p : Model) (H n k : ℕ) (ha : 0 ≤ α) : 0 ≤ waveSize p H n k α :=
  div_nonneg (mul_nonneg (by norm_num) (height_nn _ _ _ ha)) (Real.sqrt_nonneg _)

lemma Perturbation.budget (P : Perturbation h x y ε T fast H n j α) (k : ℕ) :
    boundsHeat p x y (k+1) ε T (envelope p n (speed fast ε) (waveSize p H n k α)) ∧
    mass ε T (envelope p n (speed fast ε) (waveSize p H n k α)) ≤
      waveSize p H n k α * duration p n fast ε := by
  refine ⟨?_,duration_mass (one_pos.trans_le P.large.full) _ P.param.1
    (waveSize_nn _ _ _ _ P.amp) T⟩
  rw [P.input]
  exact pair_envelope h.hh (by have := P.large.two; omega) P.param.1
    (wave_negative h.hh P.amp k)

lemma Perturbation.fast_error (P : Perturbation h x y ε T fast H n j α) (hK : Gain K)
    (hk : k+1 ≤ p.h-1+2) (ht : t ∈ Icc 0 T) :
    component p k (restU p m x y ε) t ≤ gainFactor K (dissipation p B.b) h.L * waveSize p H n k α := by
  have ha := waveSize_nn p H n k P.amp
  obtain ⟨hz,hm⟩ := P.budget k
  have hd := duration_range P.large.full fast ⟨P.param.1,P.unit⟩
  exact P.toMotion.fast_gain hK hk hz ha (hm.trans (mul_le_of_le_one_right ha hd.2))
    (fun _ hs => envelope_le _ _ (speed_pos fast P.param.1).le ha hs.1) ht

lemma Perturbation.slow_error (P : Perturbation h x y ε T fast H n j α)
    (hk : k+1 ≤ p.h-1+2) (ht : t ∈ Icc 0 T) :
    component p (k+1) (restV p m x y ε) t ≤
      slowCost (dissipation p B.b) h.L * (waveSize p H n k α * duration p n fast ε) := by
  obtain ⟨hz,hm⟩ := P.budget k
  exact (P.toMotion.rest_slow hk hz ht).trans
    (mul_le_mul_of_nonneg_left hm (slowCost_pos h.W.slope h.W.bound.pos).le)

end FoldExit.Injection
