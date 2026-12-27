module

public import Solution.Incoming.VariationSource

@[expose] public section

/-! # Source derivative at the approaching equilibrium

The endpoint derivative of the slow path and the square-root modulus
of the lower root suffice to identify the residue for each projection.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {n : ℕ} {B : Box}
  {b c σ : ℝ} {z : Contact} {w : X} {g : Chart}

def sourceSlope (p : Model) (n : ℕ) (g : Chart) (x : ℝ × X) :=
  fderiv ℝ (fun q : ℝ × X => source p n g q.1 q.2) x (1,0)

lemma source_smooth (hL : 0 < p.L) {v : X} {a : ℝ}
    (h : invariantAt p n g a v) :
    ContDiffAt ℝ 2 (fun q : ℝ × X => source p n g q.1 q.2) (a,v) := by
  have hU := h.2.2.2.2.1.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 5)
  have hG := (contDiffAt_G hL n h.2.2.2.1).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)
  exact ContDiffAt.comp (f := fun q : ℝ × X => ((0:ℝ),g.U q.1 q.2,q.2)) (a,v) hG
    (contDiffAt_const.prodMk (hU.prodMk contDiffAt_snd))

lemma sourceSlope_eq (hL : 0 < p.L) {v : X} {a : ℝ} (h : invariantAt p n g a v) :
    sourceSlope p n g (a,v) = deriv (fun x => source p n g x v) a ∧
    sourceSlope p n g (a,v) =
      fderiv ℝ (fun u => G p n 0 u v) (g.U a v) (deriv (fun x => g.U x v) a) := by
  have harg := (hasDerivAt_id a).prodMk (hasDerivAt_const a v)
  have heq : sourceSlope p n g (a,v) = deriv (fun x => source p n g x v) a :=
    (HasFDerivAt.comp_hasDerivAt a
      ((source_smooth hL h).differentiableAt (by norm_num)).hasFDerivAt harg).deriv.symm
  have hU : DifferentiableAt ℝ (fun x => g.U x v) a :=
    (HasFDerivAt.comp_hasDerivAt (l := fun y : ℝ × X => g.U y.1 y.2) a
      (h.2.2.2.2.1.differentiableAt (by norm_num)).hasFDerivAt harg).differentiableAt
  have hG : DifferentiableAt ℝ (fun u => G p n 0 u v) (g.U a v) :=
    ((contDiffAt_G hL n h.2.2.2.1).differentiableAt (by simp)).comp
      (f := fun u : X => ((0:ℝ),u,v)) (g.U a v)
      ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
  exact ⟨heq,heq.trans (hG.hasFDerivAt.comp_hasDerivAt (l := fun u => G p n 0 u v) a hU.hasDerivAt).deriv⟩

lemma ReducedWindow.invariance (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (t : ℝ) (ht : t ∈ Icc 0 z.T) :
    let g := buildChart ip.rp.fc n
    invariantAt p n g (g.low (z.path t)) (z.path t) :=
  (hc.2.2.2.2.2.2 _ (h.red.2.2.1 t ht).1 _ (h.red.2.2.1 t ht).2.1).1

lemma ReducedWindow.lower_cont (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) :
    ContinuousOn (fun t => (buildChart ip.rp.fc n).lower (z.path t)) (Icc 0 z.T) := by
  let g := buildChart ip.rp.fc n
  have ha := h.red.2.2.2.1.prodMk h.red.2.1.2.1
  intro t ht
  exact ContinuousAt.comp_continuousWithinAt
    (g := fun q : ℝ × X => g.U q.1 q.2) (f := fun s => (g.low (z.path s),z.path s))
    (h.invariance hc t ht).2.2.2.2.1.continuousAt (ha t ht)

lemma ReducedWindow.slope_at_contact (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) (hT : z.T ≤ 1) :
    let g := buildChart ip.rp.fc n
    ∃ M ≥ (0:ℝ), ∀ᶠ t in 𝓝[<] z.T,
      ‖sourceSlope p n g (g.low (z.path t),z.path t) - psi p n g z‖ ≤ M * Real.sqrt (z.T-t) := by
  intro g
  let y := fun t => (g.low (z.path t),z.path t)
  have ht := right_mem_Icc.mpr h.red.1.le
  have hinv := h.invariance hc z.T ht
  have h0 := (h.red.2.2.1 _ ht).2.2.2.2.2.1 h.red.2.2.2.2.2.1
  have hψ : sourceSlope p n g (y z.T) = psi p n g z := by
    have heq : g.low z.v = critical g z := h0
    rw [psi,← heq]
    exact (sourceSlope_eq ip.rp.fc.fb.hL hinv).1
  have hd : DifferentiableAt ℝ (sourceSlope p n g) (y z.T) :=
    (((source_smooth ip.rp.fc.fb.hL hinv).fderiv_right
      (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).clm_apply
        (contDiffAt_const (c := ((1:ℝ),(0:X))))).differentiableAt (by norm_num)
  have hy : Tendsto y (𝓝[<] z.T) (𝓝 (y z.T)) := by
    have hcy : ContinuousOn y (Icc 0 z.T) := h.red.2.2.2.1.prodMk h.red.2.1.2.1
    exact (hcy z.T ht).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT h.red.1) Ioo_subset_Icc_self)))
  obtain ⟨C,hC⟩ := hd.isBigO_sub.bound
  have hpath := h.red.2.2.2.2.2.2.2
  obtain ⟨K,hK⟩ := hpath.differentiableWithinAt.isBigO_sub.bound
  let A := Real.sqrt (12/5 * (1 + 2*ip.rp.fc.fb.C_z))
  let L := max (A * Real.sqrt |K|) |K|
  refine ⟨|C| * L, mul_nonneg (abs_nonneg _) ((abs_nonneg K).trans (le_max_right _ _)),?_⟩
  filter_upwards [Ioo_mem_nhdsLT h.red.1,hy.eventually hC,
    hK.filter_mono (nhdsWithin_mono _ Iio_subset_Iic_self)] with t ht' hCy hKt
  have hr := sub_pos.mpr ht'.2
  have h1 : z.T-t ≤ 1 := (sub_le_self _ ht'.1.le).trans hT
  have hv : ‖z.path t - z.path z.T‖ ≤ |K| * (z.T-t) := by
    refine hKt.trans ?_
    rw [Real.norm_eq_abs,abs_sub_comm,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hr.le
  have hl := low_holder_half ip.rp.fc n (h.red.2.2.1 t (Ioo_subset_Icc_self ht'))
    (h.red.2.2.1 _ ht)
  have hyb : ‖y t - y z.T‖ ≤ L * Real.sqrt (z.T-t) := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Prod.fst_sub,Real.norm_eq_abs]
      refine hl.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _)).trans ?_)
      rw [Real.sqrt_mul (abs_nonneg _),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    · rw [Prod.snd_sub]
      refine hv.trans (mul_le_mul (le_max_right _ _) ?_ hr.le
        ((abs_nonneg K).trans (le_max_right _ _)))
      exact (Real.mul_self_sqrt hr.le).symm.trans_le
        (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h1))
  rw [← hψ,mul_assoc]
  exact hCy.trans (mul_le_mul (le_abs_self _) hyb (norm_nonneg _) (abs_nonneg _))

end FoldExit.Incoming
