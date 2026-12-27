module

public import Solution.Analytic.FoldArc
public import Solution.Upper.FiniteComparison

@[expose] public section

/-! # Zero reaction on the reduced window -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}

def ZeroSlow (ip : IncomingParams p) :=
  ∀ n : ℕ, ∀ u v : X, ‖u‖ < ip.R_inc → ‖v‖ < ip.R_inc →
    G p n 0 u v = flat (-1)

lemma zero_window (hx : analyticZero p) :
    ∃ R > (0:ℝ), (∀ ip : IncomingParams p, ip.R_inc ≤ R → ZeroSlow ip) ∧
      ∀ B : Box, |center p B.b| < R → |B.b| < R → index p B = none := by
  obtain ⟨δ,hδ,hg⟩ := Metric.mem_nhds_iff.mp hx
  have hd := add_pos_of_pos_of_nonneg one_pos (embedding_nn p)
  let R := min δ (δ/(1+embedding p))
  have hr : 0 < R := lt_min hδ (div_pos hδ hd)
  have hz (y : ℝ × ℝ) (hy : ‖y‖ < δ) : p.g (y.1,y.2,0) = 0 :=
    (hg (show y ∈ Metric.ball 0 δ by rwa [Metric.mem_ball,dist_zero_right])).1
  refine ⟨R,hr,?_,?_⟩
  · intro ip hi n u v hu hv
    have hy (w : X) (hw : ‖w‖ < ip.R_inc) (x : ℝ) : |value p w x| < δ := by
      have hs := (lt_div_iff₀' hd).mp (hw.trans_le (hi.trans (min_le_right _ _)))
      refine (value_abs_le ip.rp.fc.fb.hL _ _).trans_lt ?_
      change embedding p*‖w‖ < δ
      linarith only [hs,norm_nonneg w]
    have he : pointwise p p.g 0 u v = fun _ => 0 := by
      have hu' : (fun x => p.g (value p u x,value p v x,0)) = fun _ => 0 := by
        funext x
        exact hz (value p u x,value p v x) (by
          simpa only [Prod.norm_def,Real.norm_eq_abs] using max_lt (hy u hu x) (hy v hv x))
      funext j
      rw [pointwise,hu']
      simp [analysis]
    have hb : bundle (fun _ => 0) = 0 := by
      ext j
      exact bundle_apply_of_mem (show Memℓp (fun _ : ℕ => (0:ℝ)) 2 from lp.memℓp (0 : X)) j
    rw [G,he,hb]
    simp [Q,avg,flat_zero,show proj n (0:X) = 0 by ext j; simp [proj_apply]]
  intro B hu hv
  apply FoldExit.Entry.affine_none
  refine ⟨0,0,?_⟩
  have ht : ‖(center p B.b,B.b)‖ < δ := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (max_lt hu hv).trans_le (min_le_left _ _)
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds ht)] with y hy
  simp only [hz y hy,zero_mul,add_zero]

lemma zero_family (ha : admissible p) (hx : analyticZero p) :
    ∃ (ip : IncomingParams p) (_ : OperatorWindow ip) (_ : SpatialWindow ip) (R : ℝ),
      Region ip R ∧ ZeroSlow ip ∧
      (∀ B : Box, |center p B.b| < ip.R_inc → |B.b| < ip.R_inc → index p B = none) ∧
      small p fun B E => ∃ m, Nonempty (PassageBox ip B m E) := by
  obtain ⟨ip,⟨A⟩,⟨H⟩,l,hl,h⟩ := spatial_window ha
  obtain ⟨R,M,hc⟩ := Wave.scalar_window ha
  obtain ⟨s,hs,hs',hw⟩ := region_radius ip hc
  obtain ⟨r,hr,hz,hi⟩ := zero_window hx
  have ht := lt_min hs hr
  have hu : min s r ≤ ip.R_inc := (min_le_left _ _).trans hs'
  obtain ⟨H'⟩ := Wave.spatial_restrict H ht hu
  obtain ⟨hp,hv,hk,hf,M',⟨W,U⟩⟩ := hw hs
  refine ⟨ip.withRadius ht hu,A.restrict ht hu,H',R/2,⟨hp,?_,(min_le_left _ _).trans hk,
    hf,M',W,fun u h' => U u (h'.trans_le (min_le_left _ _))⟩,hz _ (min_le_right _ _),
    fun B h₁ h₂ => hi _ (h₁.trans_le (min_le_right _ _)) (h₂.trans_le (min_le_right _ _)),
    passage_box_at ha _ ⟨l,hl,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (embedding_nn p)).trans hv
  intro b hb
  obtain ⟨K,u⟩ := h b hb
  exact ⟨K,uniform_restrict u ht hu⟩

end FoldExit.Analytic
