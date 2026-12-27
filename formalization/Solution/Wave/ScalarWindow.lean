module

public import Solution.Wave.Curvature

@[expose] public section

/-! # Local reaction bounds with the slow fluctuation separated -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wave
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate MeasureTheory
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t s T C c K E : ℝ} {n k : ℕ} {x y : Input} {m : Family} {z z' : Contact}
    {r r' : Run} {v w : X} {u u' f g : ℝ → X} {d : ℝ → ℝ}
variable {R L M a b δ α l σ : ℝ} {u₀ v₀ : X}

lemma cross_bound (A : Point →L[ℝ] Point →L[ℝ] ℝ) (hA : ‖A‖ ≤ M)
    (h : 1 ≤ A (1,0,0) (1,0,0)) (a b : ℝ) :
    2*(a^2/4-(M^2+M)*b^2) ≤ A (a,b,0) (a,b,0) := by
  let z : Point := (1,0,0)
  let w : Point := (0,1,0)
  have hz : ‖z‖ = 1 := by norm_num [z,Prod.norm_def]
  have hw : ‖w‖ = 1 := by norm_num [w,Prod.norm_def]
  have hm : 0 ≤ M := (norm_nonneg A).trans hA
  have h' (x y : Point) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (c d : ℝ) :
      -(|c| * |d| * M) ≤ c*(d*A x y) := by
    refine neg_le_of_abs_le ?_
    rw [abs_mul,abs_mul,← mul_assoc]
    have h₁ := A.le_of_opNorm_le hA x
    rw [hx,mul_one] at h₁
    have h₂ := (A x).le_of_opNorm_le h₁ y
    rw [Real.norm_eq_abs,hy,mul_one] at h₂
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  have hx : (a,b,(0:ℝ)) = a • z + b • w := by ext <;> simp [z,w]
  rw [hx]
  simp only [map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul,mul_add]
  have hu := h' z w hz hw a b
  have hv := h' w z hw hz b a
  have hvv := h' w w hw hw b b
  rw [← sq,sq_abs] at hvv
  have ht := sq_nonneg (|a|-2*M*|b|)
  rw [sub_sq,sq_abs,mul_pow,sq_abs] at ht
  change 1 ≤ A z z at h
  linarith only [ht,hu,hv,hvv,mul_le_mul_of_nonneg_left h (sq_nonneg a),
    mul_nonneg hm (sq_nonneg b)]

structure ScalarWindow (p : Model) (R M : ℝ) : Prop where
  pos : 0 < R
  one : 1 ≤ M
  diff : ∀ z : Point, ‖z‖ < R → regular p z
  fast : ∀ z : Point, ‖z‖ < R → ‖fderiv ℝ p.f z‖ ≤ M
  slow : ∀ z : Point, ‖z‖ < R → ‖fderiv ℝ p.g z‖ ≤ M
  bound : ∀ z : Point, ‖z‖ < R → ‖hessian p.f z‖ ≤ M
  positive : ∀ z : Point, ‖z‖ < R → 1 ≤ hessian p.f z (1,0,0) (1,0,0)

lemma local_op_bound {Y : Type} [NormedAddCommGroup Y] {F : Point → Y}
    (h : ContinuousAt F 0) : ∃ M : ℝ, ∀ᶠ z in 𝓝 (0:Point), ‖F z‖ < M :=
  ⟨_,h.norm.eventually (gt_mem_nhds (lt_add_one _))⟩

lemma positive_at_origin (ha : admissible p) (hc : ContinuousAt (hessian p.f) 0) :
    ∀ᶠ z in 𝓝 (0:Point), 1 < hessian p.f z (1,0,0) (1,0,0) := by
  have h₃ : ContinuousAt (fun z => hessian p.f z (1,0,0) (1,0,0)) 0 :=
    (hc.clm_apply continuousAt_const).clm_apply continuousAt_const
  exact h₃.eventually (lt_mem_nhds (show 1 < hessian p.f 0 (1,0,0) (1,0,0) by
    rw [fast_hessian ha]; norm_num))

theorem scalar_window (ha : admissible p) : ∃ R M, ScalarWindow p R M := by
  have hf : ContDiffAt ℝ ∞ p.f (0 : Point) := contDiffAt_f_reaction ha.2.2.choose_spec.2.self_of_nhds.1.1
  have hg : ContDiffAt ℝ ∞ p.g (0 : Point) := ha.2.2.choose_spec.2.self_of_nhds.1.2
  have h₁ := hf.fderiv_right (by simp : (1:WithTop ℕ∞)+1 ≤ ∞)
  have h₂ : ContinuousAt (hessian p.f) 0 :=
    (h₁.fderiv_right (by simp : (0:WithTop ℕ∞)+1 ≤ 1)).continuousAt
  obtain ⟨A,ha'⟩ := local_op_bound h₁.continuousAt
  obtain ⟨B,hb⟩ := local_op_bound (hg.fderiv_right (by simp : (1:WithTop ℕ∞)+1 ≤ ∞)).continuousAt
  obtain ⟨C,hc⟩ := local_op_bound (F := hessian p.f) h₂
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp
    (ha.2.2.choose_spec.2.and (ha'.and (hb.and (hc.and (positive_at_origin ha h₂)))))
  have hv := fun (z : Point) (hz : ‖z‖ < R) => h (show dist z 0 < R by rwa [dist_zero_right])
  refine ⟨R,max (max 1 A) (max B C),hR,(le_max_left _ _).trans (le_max_left _ _),
    fun z hz => (hv z hz).1.1,fun z hz => (hv z hz).2.1.le.trans ?_,
    fun z hz => (hv z hz).2.2.1.le.trans ?_,fun z hz => (hv z hz).2.2.2.1.le.trans ?_,
    fun z hz => (hv z hz).2.2.2.2.le⟩
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

lemma ScalarWindow.lower (h : ScalarWindow p R M) {u v : ℝ}
    (hz : ‖(a,b,e)‖ < R) (hw : ‖(u,v,e)‖ < R) :
    (u-a)^2/4 - (M^2+M)*(v-b)^2 ≤
      p.f (u,v,e) - p.f (a,b,e) - fderiv ℝ p.f (a,b,e) (u-a,v-b,0) := by
  have he : (u,v,e) - (a,b,e) = (u-a,v-b,0) := by ext <;> simp
  rw [← he]
  apply hessian_lower hz hw (fun z ht => contDiffAt_f_reaction (h.diff z ht).1)
  intro z ht
  rw [he]
  exact cross_bound _ (h.bound z ht) (h.positive z ht) _ _

end FoldExit.Wave
