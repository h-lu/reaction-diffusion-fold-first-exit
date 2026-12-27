module

public import Solution.Boundary.TraceSeparation

@[expose] public section

/-! # High frequency limits of the two response multipliers -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Boundary

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary FoldExit.Homogeneous FoldExit.Curvature FoldExit.Density
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X} {u' v' w' z' : X}

def rootSymbol (p : Model) (B : Box) (j : ℕ) :=
  lowerFactor p (center p B.b) B.b j

lemma root_limits (hl : 0 < p.L) (B : Box) :
    Tendsto (rootSymbol p B) atTop (𝓝 0) ∧
    Tendsto (fun j => μ p j * rootSymbol p B j) atTop (𝓝 (dy p.f (state p B))) := by
  have ht : Tendsto (fun j => μ p j - dx p.f (state p B)) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [(frequency_limit hl).eventually (eventually_ge_atTop (a+dx p.f (state p B)))]
      with j hj
    exact le_sub_iff_add_le.mpr hj
  have hm := ht.const_div_atTop (dy p.f (state p B))
  refine ⟨hm,?_⟩
  have hh := (hm.const_mul (dx p.f (state p B))).const_add (dy p.f (state p B))
  rw [mul_zero,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
  change dy p.f (state p B) + dx p.f (state p B) * (dy p.f (state p B) /
    (μ p j - dx p.f (state p B))) = μ p j * (dy p.f (state p B) / (μ p j - dx p.f (state p B)))
  field_simp
  ring

lemma gain_polynomial (W : Sensitivity.Domain ip B m) (hb : 0 < B.b) (k : ℕ) :
    Tendsto (fun j => μ p j ^ k * gain ip B m j) atTop (𝓝 0) := by
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    ((frequency_limit ip.rp.fc.fb.hL).atTop_mul_const hb)).const_mul
      (growth (2*W.op.linear) / B.b^k)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro j
    exact mul_nonneg (pow_nonneg (mu_nonneg p j) _) (gain_pos ip B m j).le
  intro j
  refine (mul_le_mul_of_nonneg_left (gain_decay W j) (pow_nonneg (mu_nonneg p j) _)).trans_eq ?_
  dsimp only [Function.comp_apply]
  rw [mul_pow,neg_mul]
  field_simp

lemma symbol_decay (W : Sensitivity.Domain ip B m) (hb : 0 < B.b) (k : ℕ) :
    Tendsto (fun j => μ p j ^ k * symbol ip B m j) atTop (𝓝 0) := by
  have ht := (frequency_limit ip.rp.fc.fb.hL).inv_tendsto_atTop
  have hc : Continuous (fun r : ℝ => r^2-dy (dx p.f) 0*r+dy (dy p.f) 0/2) := by fun_prop
  have hh := (gain_polynomial W hb k).mul (gain_polynomial W hb 0)
  have hm := (((hc.tendsto _).comp ht).mul hh).const_mul (-2)
  simp only [mul_zero] at hm
  refine hm.congr fun j => ?_
  simp only [Function.comp_apply,symbol,weightAt,curvature,pow_zero,Pi.inv_apply]
  ring

lemma linear_limit (hl : 0 < p.L)
    (ht : Tendsto (fun j => c * μ p j) atTop (𝓝 b)) : c = 0 ∧ b = 0 := by
  have he := ht.mul (frequency_limit hl).inv_tendsto_atTop
  rw [mul_zero] at he
  have hc : c = 0 := by
    apply tendsto_nhds_unique (f:=fun _ : ℕ => c) (l:=atTop) tendsto_const_nhds
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    rw [Pi.inv_apply,mul_assoc,mul_inv_cancel₀ (mu_pos hl hj).ne',mul_one]
  simp only [hc,zero_mul] at ht
  exact ⟨hc,tendsto_nhds_unique ht tendsto_const_nhds⟩

end FoldExit.Boundary
