module

public import Solution.Span.MeanExpansion

public section

/-! # Reconstruction from the mean and the slow coordinate on the graph -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Span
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
  {u v w z u₀ v₀ u' v' : X} {U V f g : ℝ → X}
open FoldExit.CoeffError FoldExit.SmoothGraph
variable {H : OperatorWindow ip}
variable {B₀ : Bounds h a}

lemma decay_le (p : Model) (ht : s ≤ t) : decay p s t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg (mu_nonneg p 1) (by norm_num))) (sub_nonneg.mpr ht))

lemma ax_le (r q : Run) (δ t : ℝ) : |ax r q δ t| ≤ ‖ux r q δ t‖ :=
  lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) (ux r q δ t) 0

lemma Slab.coords (P : Slab h a ε r q δ s T) :
    ContinuousOn (ax r q δ) (Icc s T) ∧ ContinuousOn (vx r q δ) (Icc s T) ∧
      ContinuousOn (ux r q δ) (Icc s T) :=
  ⟨avgCLM.continuous.comp_continuousOn P.mild.1.2.1,P.mild.2.1.2.1,P.mild.1.2.1⟩

lemma Slab.initial (P : Slab h a ε r q δ s T) (he : ReadyAt B₀ ε)
    (hd : Fields p j (ux r q δ s) (vx r q δ s) A) :
    ‖residualX ip r q δ s‖ ≤ (1+B₀.K)*A := by
  have hs := left_mem_Icc.mpr P.order
  have hx := (P.first _ hs).geometry he
  have hy := (P.second _ hs).geometry he
  unfold residualX remPath Transport.residual
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hd.fast.norm (hy.dist hx B₀.surface hd.fast.norm
    hd.slow.norm)).trans_eq (by ring))

lemma Slab.reconstruct (P : Slab h a ε r q δ s T) (he : ReadyAt B₀ ε)
    (ht : t ∈ Icc s T) (ha : |ax r q δ t| ≤ A) (hv : ‖vx r q δ t‖ ≤ A) :
    ‖ux r q δ t‖ ≤ ‖residualX ip r q δ t‖+B₀.K*A := by
  have hx := (P.first _ ht).geometry he
  have hy := (P.second _ ht).geometry he
  have hf := (B₀.surface.pair 0 (a := avg (q.u (t+δ))) (b := avg (r.u t))
    (hist_mem.mp (domain_hist hy.path)) (hist_mem.mp (domain_hist hx.path))
    (show ‖(avg (q.u (t+δ)),q.v (t+δ))-(avg (r.u t),r.v t)‖ ≤ A by
      rw [Prod.norm_def]; exact max_le ha hv)).1
  have hd : ux r q δ t = residualX ip r q δ t +
      (refU ip (q.u (t+δ)) (q.v (t+δ))-refU ip (r.u t) (r.v t)) := by
    unfold ux residualX remPath Transport.residual
    abel
  rw [hd]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hf)

lemma Visit.normal (P : Visit h a ε r t) (he : ReadyAt B₀ ε) (v : X) :
    |normalAt ip r t v| ≤ B₀.C*‖v‖ := by
  have ht := (B₀.rates.chart 0 _ (P.geometry he).path).first (by decide)
  have hx := (fderiv ℝ (flux ip) (avg (r.u t),r.v t)).le_of_opNorm_le ht (0,v)
  change |fderiv ℝ (flux ip) (avg (r.u t),r.v t) (0,v)| ≤ _
  simpa only [Real.norm_eq_abs,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using hx

lemma Slab.move (P : Slab h a ε r q δ s T) (he : ReadyAt B₀ ε)
    (H₀ : Sustained p r q δ s T A) (ht : t ∈ Icc s T) (hu : s ≤ c) (hc : c ≤ t) :
    ‖vx r q δ t-vx r q δ c‖ ≤ ε*(B₀.L*A)*(t-c) :=
  left_estimate hc (mul_nonneg P.eps.le (mul_nonneg B₀.hl.le H₀.1.fast.nn))
    (P.coords.2.1.mono (Icc_subset_Icc hu ht.2))
    (fun _ hx => P.slow he H₀ ⟨hu.trans hx.1.le,hx.2.le.trans ht.2⟩)

end FoldExit.Span
