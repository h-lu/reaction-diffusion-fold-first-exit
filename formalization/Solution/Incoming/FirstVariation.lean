module

public import Solution.Incoming.ReducedWindow
public import Solution.Incoming.LinearLip

@[expose] public section

/-! # First variation of the incoming slow equation

For positive slow times the elliptic equation uses the actual velocity.
Writing its right hand side in negative norm extends the expression to
the rough initial input without applying the Laplacian as an X operator.
-/

noncomputable section
open Set Filter Topology
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {n : ℕ}
    {b c σ : ℝ} {z : Contact} {w : X}

lemma ReducedWindow.slow_bound (h : ReducedWindow ip D n b c σ z w)
    {s t : ℝ} (hs : s ∈ Icc 0 z.T) (ht : t ∈ Icc 0 z.T) :
    let g := buildChart ip.rp.fc n
    ‖slow p n g (z.path s) - slow p n g (z.path t)‖ ≤
      ip.rp.C_slow_H * Real.sqrt ‖z.path s - z.path t‖ := by
  have hv := fun t (ht : t ∈ Icc 0 z.T) => (h.path _ ht).1.trans_le D.hinc
  have ha := fun t (ht : t ∈ Icc 0 z.T) =>
    ((h.path _ ht).2.trans (half_lt_self D.hR)).trans_le (D.hinc.trans ip.hR_inc_le_A)
  exact slow_holder_half ip.rp n (h.red.2.2.1 _ hs) (h.red.2.2.1 _ ht)
    ((hv _ hs).trans_le ip.hR_inc_le_V) ((hv _ ht).trans_le ip.hR_inc_le_V)
    (((norm_Q_le _).trans_lt (hv _ hs)).trans_le ip.hR_inc_le_Z)
    (((norm_Q_le _).trans_lt (hv _ ht)).trans_le ip.hR_inc_le_Z) (ha _ hs) (ha _ ht)

lemma slow_H_pos (rp : ReducedParams p) : 0 < rp.C_slow_H := by
  rw [rp.hC_slow_H_eq]
  have := rp.hL_G_ge
  have := rp.fc.fb.gp.hC_v_pos
  have := rp.fc.fb.hC_z_pos
  positivity

lemma ReducedWindow.slow_continuous (h : ReducedWindow ip D n b c σ z w) :
    ContinuousOn (fun t => slow p n (buildChart ip.rp.fc n) (z.path t)) (Icc 0 z.T) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hH := slow_H_pos ip.rp
  obtain ⟨d,hd,hd'⟩ := Metric.continuousWithinAt_iff.mp (h.red.2.1.2.1 _ ht)
    ((ε/ip.rp.C_slow_H)^2) (by positivity)
  refine ⟨d,hd,?_⟩
  intro s hs hst
  have hh := hd' hs hst
  rw [dist_eq_norm] at hh ⊢
  refine (h.slow_bound hs ht).trans_lt ?_
  rw [← lt_div_iff₀' hH]
  exact (Real.sqrt_lt_sqrt (norm_nonneg _) hh).trans_eq (Real.sqrt_sq (by positivity))

lemma ReducedWindow.velocity (h : ReducedWindow ip D n b c σ z w)
    {t : ℝ} (ht : t ∈ Ioo 0 z.T) :
    let g := buildChart ip.rp.fc n
    ∃ V : X, proj n V = V ∧ lap p (z.path t) (V - slow p n g (z.path t)) ∧
      HasDerivWithinAt z.path V (Iic t) t := by
  intro g
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.slow_continuous
  have hM0 := (norm_nonneg _).trans (hM _ (left_mem_Icc.mpr h.red.1.le))
  have hs := half_pos ht.1
  have hst := half_lt_self ht.1
  obtain ⟨C,hC,hhol⟩ := mild_holder_half one_pos hs (hst.trans ht.2).le hM0
    (mild_mono h.red.2.1 Ico_subset_Icc_self) (h.slow_continuous.mono Ico_subset_Icc_self)
    (fun s hs => hM s (Ico_subset_Icc_self hs))
  have hm := mild_restrict_right zero_le_one hs.le hst.le
    (mild_mono h.red.2.1 (Icc_subset_Icc_right ht.2.le))
  have hH := slow_H_pos ip.rp
  have hforcing : ∀ s ∈ Icc (t/2) t,
      ‖slow p n g (z.path s) - slow p n g (z.path t)‖ ≤
      ip.rp.C_slow_H * Real.sqrt C * (t-s) ^ (1/4:ℝ) := by
    intro s hs'
    have hu := hhol s ⟨hs'.1,hs'.2.trans_lt ht.2⟩ t ⟨hst.le,ht.2⟩ hs'.2
    rw [norm_sub_rev] at hu
    refine (h.slow_bound ⟨hs.le.trans hs'.1,hs'.2.trans ht.2.le⟩ (Ioo_subset_Icc_self ht)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hH.le
    refine (Real.sqrt_le_sqrt hu).trans_eq ?_
    rw [Real.sqrt_mul hC.le]
    congr 1
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (sub_nonneg.mpr hs'.2)]
    norm_num
  obtain ⟨_,hl,hd⟩ := mild_lap_and_deriv_of_holder one_pos hst (by norm_num : (0:ℝ)<1/4)
    (by norm_num) (by positivity) hm
    (h.slow_continuous.mono (Icc_subset_Icc hs.le ht.2.le)) hforcing
  simp only [inv_one,one_smul] at hl hd
  refine ⟨_,?_,hl,hd⟩
  exact reduced_velocity_projected (h.red.2.2.1 t (Ioo_subset_Icc_self ht)).1.1 hl

def reducedDrift (fc : FoldChartParams p) (n : ℕ) (v : X) :=
  lapToNeg1 p v + invQCLM p (slow p n (buildChart fc n) v)

def incomingR (fc : FoldChartParams p) (n : ℕ) (v : X) :=
  let g := buildChart fc n
  solveLin fc n v (duNeg1 fc n v (reducedDrift fc n v) - F₁ p n (g.lower v) v)

def incomingK (fc : FoldChartParams p) (n : ℕ) (v : X) :=
  let u := (buildChart fc n).lower v
  fderiv ℝ (fun y => G p n 0 y v) u (incomingR fc n v) + G₁ p n u v

lemma proj_lower_deriv (fc : FoldChartParams p) (n : ℕ) {v : X}
    (hon : onLower p n (buildChart fc n) v) (hh : 0 < (buildChart fc n).height v)
    (V : X) :
    proj n (fderiv ℝ (buildChart fc n).lower v V) = fderiv ℝ (buildChart fc n).lower v V := by
  let g := buildChart fc n
  have hv : ‖v‖ < fc.fb.gp.R_g := by
    have h : ‖v‖ < fc.V_c := hon.1.2.1
    linarith only [h,fc.hV_eq,fc.fb.hV₀_pos,fc.fb.hV₀_le,fc.fb.gp.hV_le_R]
  have hd : DifferentiableAt ℝ g.lower v := by
    have hd₁ : DifferentiableAt ℝ g.low v := (hon.2.2.2.2.2.2 hh).2.1.differentiableAt (by norm_num)
    have hd₂ : DifferentiableAt ℝ (fun y : ℝ × X => g.U y.1 y.2) (g.low v,v) := by
      have hfl := (contDiffAt_graphFluct_five fc.fb.hL fc.fb.gp n (g.low v) hv).differentiableAt
        (by norm_num)
      exact (Geometry.flatCLM.differentiableAt.comp _ differentiableAt_fst).add hfl
    exact hd₂.comp (f := fun y : X => (g.low y,y)) v (hd₁.prodMk differentiableAt_id)
  have heq : (projCLM n ∘ g.lower) =ᶠ[𝓝 v] g.lower := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hv)] with y hy
    rw [Function.comp_apply,projCLM_eq_proj]
    exact proj_graphU fc.fb.hL fc.fb.gp n (g.low y) hy
  have h := (projCLM n).hasFDerivAt.comp v hd.hasFDerivAt
  have he := h.fderiv
  rw [heq.fderiv_eq] at he
  have hh' := congrArg (fun A : X →L[ℝ] X => A V) he.symm
  change projCLM n (fderiv ℝ g.lower v V) = fderiv ℝ g.lower v V at hh'
  rwa [projCLM_eq_proj] at hh'

lemma incomingK_spec (fc : FoldChartParams p) (n : ℕ) {v V : X}
    (hon : onLower p n (buildChart fc n) v) (hh : 0 < (buildChart fc n).height v)
    (hsafe : safe p 0 ((buildChart fc n).lower v) v)
    (hl : lap p v (V - slow p n (buildChart fc n) v)) :
    incomingAt p n (buildChart fc n) v V (incomingR fc n v) (incomingK fc n v) := by
  let g := buildChart fc n
  have hp := reduced_velocity_projected hon.1.1 hl
  have he : reducedDrift fc n v = invQCLM p V := by
    rw [reducedDrift,← invQCLM_of_lap hl,← map_add,sub_add_cancel]
  have hF : proj n (F₁ p n (g.lower v) v) = F₁ p n (g.lower v) v := by
    rw [F₁,deriv_F_e fc.fb.hL n hsafe,proj_idem]
  have hw : proj n (fderiv ℝ g.lower v V - F₁ p n (g.lower v) v) =
      fderiv ℝ g.lower v V - F₁ p n (g.lower v) v := by
    rw [← projCLM_eq_proj,map_sub,projCLM_eq_proj,projCLM_eq_proj,proj_lower_deriv fc n hon hh,hF]
  have hs := solveLin_spec fc n hon hh hw
  refine ⟨hl,?_,?_,rfl⟩
  · unfold incomingR
    rw [he,duNeg1_invQ_eq_fderiv_lower fc n hon hh hp]
    exact hs.1
  · unfold incomingR
    rw [he,duNeg1_invQ_eq_fderiv_lower fc n hon hh hp]
    exact hs.2

theorem ReducedWindow.incomingAt (h : ReducedWindow ip D n b c σ z w)
    {t : ℝ} (ht : t ∈ Ioo 0 z.T) :
    ∃ V R, FoldExit.incomingAt p n (buildChart ip.rp.fc n) (z.path t) V R
      (incomingK ip.rp.fc n (z.path t)) := by
  obtain ⟨V,_,hl,_⟩ := h.velocity ht
  obtain ⟨hv,ha⟩ := h.path _ (Ioo_subset_Icc_self ht)
  have hu := D.graph n (ha.trans (half_lt_self D.hR)) hv
  have hsafe := ip.hsafe_ball 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ hu (hv.trans_le D.hinc)
  exact ⟨V,_,incomingK_spec ip.rp.fc n (h.red.2.2.1 t (Ioo_subset_Icc_self ht))
    (h.red.2.2.2.2.1 t (Ioo_subset_Ico_self ht)) hsafe hl⟩

end FoldExit.Incoming
