module

public import Solution.Incoming.PoleOperators

@[expose] public section

/-! # The pole of K along a fixed reduced path -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {n : ℕ} {B : Box}
    {b c σ : ℝ} {z : Contact} {w : X} {J : LagRates}

structure PathBound (ip : IncomingParams p) (n : ℕ) (v : X) (M : ℝ) : Prop where
  drift : ‖reducedDrift ip.rp.fc n v‖ ≤ M
  fast : ‖F₁ p n ((buildChart ip.rp.fc n).lower v) v‖ ≤ M
  slow : ‖G₁ p n ((buildChart ip.rp.fc n).lower v) v‖ ≤ M
  fastDirection : ‖fderiv ℝ (fun u => G p n 0 u v) ((buildChart ip.rp.fc n).lower v)‖ ≤ M
  joint : ‖fderiv ℝ (jointSlow p n) (0,(buildChart ip.rp.fc n).lower v,v)‖ ≤ M

lemma ReducedWindow.compact_bounds (h : ReducedWindow ip D n b c σ z w)
    (hc : chartOK p n (buildChart ip.rp.fc n) B) :
    ∃ M ≥ (0:ℝ), ∀ t ∈ Icc 0 z.T, PathBound ip n (z.path t) M := by
  let g := buildChart ip.rp.fc n
  let u := fun t => g.lower (z.path t)
  have hv := h.red.2.1.2.1
  have hu := h.lower_cont hc
  have hd : ContinuousOn (fun t => reducedDrift ip.rp.fc n (z.path t)) (Icc 0 z.T) :=
    ((lapToNeg1 p).continuous.comp_continuousOn hv).add
      ((invQCLM p).continuous.comp_continuousOn h.slow_continuous)
  have hs := fun t ht => (h.invariance hc t ht).2.2.2.1
  obtain ⟨hf,_⟩ := partial_reaction_continuous hu hv (F p n)
    fun t ht => contDiffAt_F ip.rp.fc.fb.hL n (hs t ht)
  obtain ⟨hg,hgu⟩ := partial_reaction_continuous hu hv (G p n)
    fun t ht => contDiffAt_G ip.rp.fc.fb.hL n (hs t ht)
  have hx : ContinuousOn (fun t => ((0:ℝ),u t,z.path t)) (Icc 0 z.T) :=
    continuousOn_const.prodMk (hu.prodMk hv)
  have hj : ContinuousOn (fun t => fderiv ℝ (jointSlow p n) (0,u t,z.path t)) (Icc 0 z.T) :=
    fun t ht => ContinuousAt.comp_continuousWithinAt (f := fun t => ((0:ℝ),u t,z.path t))
      (g := fun y => fderiv ℝ (jointSlow p n) y)
      ((contDiffAt_G ip.rp.fc.fb.hL n (hs t ht)).fderiv_right
        (by simp : (1:WithTop ℕ∞) + 1 ≤ ∞)).continuousAt (hx t ht)
  obtain ⟨d,hd'⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  obtain ⟨f,hf'⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨a,hg'⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  obtain ⟨u',hu'⟩ := isCompact_Icc.exists_bound_of_continuousOn hgu
  obtain ⟨j,hj'⟩ := isCompact_Icc.exists_bound_of_continuousOn hj
  refine ⟨max 0 (max d (max f (max a (max u' j)))),le_max_left _ _,?_⟩
  intro t ht
  refine ⟨(hd' t ht).trans ?_,(hf' t ht).trans ?_,(hg' t ht).trans ?_,
    (hu' t ht).trans ?_,(hj' t ht).trans ?_⟩ <;> simp [le_max_iff]

def poleBound (ip : IncomingParams p) (J : LagRates) (M N : ℝ) :=
  M * (invLinearBound ip.rp.fc * (driftBound ip * M + M) +
    ((J.A+J.B)/J.c) * (5/4)) + M + N

lemma poleBound_nonneg (ip : IncomingParams p) (J : LagRates) {M N : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) : 0 ≤ poleBound ip J M N := by
  have := J.hc
  have := J.hA
  have := J.hB
  obtain ⟨hl,hd,_⟩ := pole_coefficients ip
  unfold poleBound
  positivity

lemma RootTube.at_path (tube : RootTube ip D n b z J) {t : ℝ} (ht : t ∈ Ico (b/4) z.T)
    (hr1 : z.T-t ≤ 1) {V : X} (hp : proj n V = V)
    (hl : lap p (z.path t) (V - slow p n (buildChart ip.rp.fc n) (z.path t))) :
    MovingRoot ip n z J (z.T-t) 0 ((buildChart ip.rp.fc n).lower (z.path t)) (z.path t) := by
  obtain ⟨hon,hv,ha,_⟩ := tube.path t ht
  exact (tube.current t ht hr1 (e := 0) ⟨le_rfl,ip.he_safe_pos.le⟩
    (D.graph n ha hv) hv hon.1.1 (by
      rw [sub_self,norm_zero]
      exact mul_nonneg J.hδ.le (sub_nonneg.mpr ht.2.le)) hp hl).2

lemma RootTube.pole_bound (tube : RootTube ip D n b z J) {t : ℝ} (ht : t ∈ Ico (b/4) z.T)
    (hr1 : z.T-t ≤ 1) {V : X} (hp : proj n V = V)
    (hl : lap p (z.path t) (V - slow p n (buildChart ip.rp.fc n) (z.path t)))
    {M N : ℝ} (hb : PathBound ip n (z.path t) M)
    (hinv : invariantAt p n (buildChart ip.rp.fc n) ((buildChart ip.rp.fc n).low (z.path t))
      (z.path t))
    (hψ : let g := buildChart ip.rp.fc n
      ‖sourceSlope p n g (g.low (z.path t),z.path t) - psi p n g z‖ ≤ N * Real.sqrt (z.T-t)) :
    ‖incomingK ip.rp.fc n (z.path t) + (z.T-t)⁻¹ • contactResidue p n (buildChart ip.rp.fc n) z‖ ≤
      poleBound ip J M N / Real.sqrt (z.T-t) := by
  let fc := ip.rp.fc
  let g := buildChart fc n
  let v := z.path t
  let r := z.T-t
  let a := g.low v
  let U := deriv (fun s => g.U s v) a
  let F₀ := F₁ p n (g.lower v) v
  let W := stableDrift fc n v (invQCLM p V) - F₀
  have hr : 0 < r := sub_pos.mpr ht.2
  obtain ⟨hon,hv,ha,hH⟩ := tube.path t ht
  have hh := (by positivity : 0 < r/4).trans_le hH
  have heq : reducedDrift fc n v = invQCLM p V := by
    rw [reducedDrift,← invQCLM_of_lap hl,← map_add,sub_add_cancel]
  have hV : ‖invQCLM p V‖ ≤ M := heq ▸ hb.drift
  obtain ⟨hlin,hdr,_⟩ := pole_coefficients ip
  have hW : ‖W‖ ≤ driftBound ip * M + M :=
    (norm_sub_le _ _).trans (add_le_add
      ((stableDrift_bound (D := D) hon hv ha _).trans (mul_le_mul_of_nonneg_left hV hdr)) hb.fast)
  have hR : ‖solveLin fc n v W‖ ≤ invLinearBound fc * (driftBound ip * M + M) / Real.sqrt r := by
    have h := solveLin_sqrt fc n hon hr hr1 hH W
    exact h.trans ((mul_le_mul_of_nonneg_left hW (div_nonneg hlin (Real.sqrt_nonneg _))).trans_eq
      (div_mul_eq_mul_div _ _ _))
  have hvr : ‖v‖ < fc.fb.gp.R_g := by
    have hv' : ‖v‖ < fc.V_c := hon.1.2.1
    linarith only [hv',fc.hV_eq,fc.fb.hV₀_pos,fc.fb.hV₀_le,fc.fb.gp.hV_le_R]
  have hU : ‖U‖ ≤ 5/4 := norm_deriv_graphU_a_le' fc.fb.hL fc.fb.gp n a hvr
  have hd := (tube.at_path ht hr1 hp hl).pole tube.k tube.nu hr (by rw [sub_sub_cancel]) hp hl
  have hψ' : ‖fderiv ℝ (fun u => G p n 0 u v) (g.lower v) U - psi p n g z‖ ≤
      N * Real.sqrt r := by
    have he : sourceSlope p n g (a,v) = fderiv ℝ (fun u => G p n 0 u v) (g.lower v) U :=
      (sourceSlope_eq fc.fb.hL hinv).2
    rw [← he]
    exact hψ
  have hsplit : incomingR fc n v = solveLin fc n v W +
      (fderiv ℝ g.low v V / deriv (fun s => speed p n g s v) a) • U := by
    dsimp only [incomingR]
    rw [heq]
    exact inverse_drift_split fc n hon hh hp F₀
  dsimp only [incomingK,contactResidue]
  rw [hsplit]
  exact source_pole_bound hr hr1 tube.k hR hU hd hb.fastDirection hb.slow hψ'

end FoldExit.Incoming
