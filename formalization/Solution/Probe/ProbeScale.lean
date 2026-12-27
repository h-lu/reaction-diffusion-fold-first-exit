module

public import Solution.Probe.ProbeTransfer

@[expose] public section

/-! # Comparison of fast and slow perturbation scales -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Probe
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
  {J : Upper.Context h} {r : Run}
  {u v w z u₀ v₀ u' v' : X} {U V f : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
open FoldExit.Span FoldExit.Shift FoldExit.Match FoldExit.Sensitivity FoldExit.Relaxation
variable {W : Sensitivity.Domain ip B m} {H : ℕ} {N φ ψ : ℕ → ℕ} {ys : ℕ → Input} {e g ξ μ₀ : ℕ → ℝ}
variable {lam : Option ℝ} {hl : 0 < p.L} {F₀ : ℕ → Input → Exit} {τ E' : ℝ} {A₀ : Airy} {a₀ b₀ : Exit}
open FoldExit.Separation FoldExit.Injection FoldExit.Leakage
variable {fast : Bool} {d l : ℕ} {α : ℝ} {D₁ : Box} {R₁ : Linearized W (down p x.2)}

abbrev slowUnit (p : Model) (d : ℕ) (α : ℝ) (N : ℕ → ℕ) (i : ℕ) :=
  Separation.mass p p.h (N i) α / μ p (N i)^d

abbrev unitSeq (p : Model) (fast : Bool) (d : ℕ) (α : ℝ) (N : ℕ → ℕ)
    (e : ℕ → ℝ) (i : ℕ) :=
  unitChange p fast d p.h (N i) α (e i)

lemma slow_rates (hl : 0 < p.L) (hh : 1 ≤ p.h) (ha : 0 < α) (hn : Tendsto N atTop atTop)
    (d : ℕ) :
    Tendsto (slowUnit p d α N) atTop (𝓝[>] 0) ∧
    Tendsto (fun i => slowUnit p d α N i * μ p (N i)) atTop (𝓝 0) ∧
    Tendsto (fun i => slowUnit p d α N i * q p (N i)^d) atTop (𝓝 0) := by
  obtain ⟨hg,hz⟩ := Wide.wave_rates hl hh ha hn
  have hs := (tendsto_nhdsWithin_iff.mp hg).1
  have hb : ∀ᶠ i in atTop, 0 < slowUnit p d α N i ∧
      slowUnit p d α N i ≤ massSeq p p.h N α i ∧ 1 ≤ μ p (N i) := by
    filter_upwards [hg.eventually self_mem_nhdsWithin,
      ((Curvature.frequency_limit hl).comp hn).eventually (eventually_ge_atTop 1)] with i hi hμ
    have h₀ : 0 < massSeq p p.h N α i := hi
    have hu := one_le_pow₀ hμ (n:=d)
    exact ⟨div_pos h₀ (one_pos.trans_le hu),div_le_self h₀.le hu,hμ⟩
  have hu := hs.const_mul ((2:ℝ)^d)
  rw [mul_zero] at hu
  have ht : Tendsto (slowUnit p d α N) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero' (hb.mono fun _ hi => hi.1.le)
      (hb.mono fun _ hi => hi.2.1) hs,hb.mono fun _ hi => hi.1⟩
  refine ⟨ht,Wide.squeeze_rate (C:=1) ht
      (hb.mono fun _ hi => zero_le_one.trans hi.2.2) hz
      (hb.mono fun i hi => hi.2.1.trans_eq (one_mul _).symm),
    squeeze_zero' (hb.mono fun _ hi => mul_nonneg hi.1.le (pow_nonneg (q_pos _ _).le _)) ?_ hu⟩
  filter_upwards [hb] with i hi
  have hq : q p (N i) ≤ 2*μ p (N i) := by unfold q; linarith only [hi.2.2]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (q_pos _ _).le hq d) hi.1.le).trans_eq
  rw [slowUnit,mul_pow,mul_left_comm,div_mul_cancel₀ _ (pow_ne_zero _ (one_pos.trans_le hi.2.2).ne')]

lemma fast_fine (hl : 0 < p.L) (hh : 1 ≤ p.h) (ha : 0 < α) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] 0)) (d : ℕ) : Fine e (unitSeq p true d α N e) := by
  have hm := (Wide.wave_rates hl hh ha hn).1
  have ht := (Wide.self_fine he).ratio.mul (tendsto_nhdsWithin_iff.mp hm).1
  rw [zero_mul] at ht
  refine ⟨he,?_,ht.congr' (Eventually.of_forall fun i => ?_)⟩
  · filter_upwards [he.eventually self_mem_nhdsWithin,hm.eventually self_mem_nhdsWithin]
      with i hi hg
    exact mul_pos hi hg
  exact div_mul_eq_mul_div _ _ _

end FoldExit.Probe
