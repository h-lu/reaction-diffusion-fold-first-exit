module

public import Solution.Estimate.SharpFamily

@[expose] public section

/-! # Continuous dependence on the input on the common physical-time interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate MeasureTheory
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t s T C c K E : ℝ} {n k : ℕ} {x y : Input} {m : Family} {z z' : Contact}
    {r r' : Run} {v w : X} {u u' f g : ℝ → X} {d : ℝ → ℝ}

lemma mild_gap (ht : t ∈ Icc 0 T) (hs : 0 ≤ s) (hd : ContinuousOn d (Icc 0 T))
    (h : mild p n s 0 (Icc 0 T) v f u) (h' : mild p k s 0 (Icc 0 T) w g u')
    (hc : ‖v-w‖ ≤ c) (hb : ∀ y ∈ Icc 0 T, ‖f y-g y‖ ≤ K*d y) :
    ‖u t-u' t‖ ≤ c+K*∫ y in (0:ℝ)..t, d y := by
  obtain ⟨_,hi,he⟩ := h.2.2 t ht
  obtain ⟨_,hi',he'⟩ := h'.2.2 t ht
  have hd' : IntervalIntegrable d volume 0 t := (hd.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  rw [he,he',add_sub_add_comm,← intervalIntegral.integral_sub hi hi',
    ← intervalIntegral.integral_const_mul]
  refine (norm_add_le _ _).trans (add_le_add
    ((heat_difference p (mul_nonneg hs (sub_nonneg.mpr ht.1)) _ _).trans hc) ?_)
  apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _ (hd'.const_mul K)
  filter_upwards with y hy
  exact (heat_difference p (mul_nonneg hs (sub_nonneg.mpr hy.2)) _ _).trans
    (hb y ⟨hy.1.le,hy.2.trans ht.2⟩)

lemma projection_gap (hh : 1 ≤ p.h) (n : ℕ) (u v : X) :
    ‖proj n (down p u)-proj n (down p v)‖ ≤ ‖u-v‖ := by
  have hc : ‖downCLM p hh‖ ≤ 1 := by unfold downCLM; apply norm_diagCLM_le
  have he := (norm_proj_le n (downCLM p hh (u-v))).trans
    ((downCLM p hh).le_of_opNorm_le hc _)
  rwa [← projCLM_eq_proj,map_sub,map_sub,downCLM_eq_down,downCLM_eq_down,
    projCLM_eq_proj,projCLM_eq_proj,one_mul] at he

def distance (r r' : Run) (t : ℝ) := max ‖r.u t-r'.u t‖ ‖r.v t-r'.v t‖

def lipschitz (ip : IncomingParams p) (e : ℝ) := max ip.L_F_e (e*ip.L_G_e)

lemma lip_pos (ip : IncomingParams p) (e : ℝ) : 0 < lipschitz ip e :=
  (one_pos.trans_le ip.hL_F_e_ge).trans_le (le_max_left _ _)

lemma inside (h : Entry S J q₀ n e x z r) (ht : t ∈ Icc 0 r.t) :
    ‖r.u t‖ < ip.R_inc ∧ ‖r.v t‖ < ip.R_inc :=
  let hv := h.stopped.small _ ht
  ⟨hv.1.trans_le (S.hRD.trans D.hinc),hv.2.trans_le (S.hRD.trans D.hinc)⟩

lemma source_gap (h : Entry S J q₀ n e x z r) (h' : Entry S J q₀ n e y z' r')
    (ht : t ∈ Icc 0 r.t) (ht' : t ∈ Icc 0 r'.t) :
    ‖F p n e (r.u t) (r.v t)-F p n e (r'.u t) (r'.v t)‖ ≤ lipschitz ip e * distance r r' t ∧
    ‖e • G p n e (r.u t) (r.v t)-e • G p n e (r'.u t) (r'.v t)‖ ≤
      lipschitz ip e * distance r r' t := by
  obtain ⟨hu,hv⟩ := inside h ht
  obtain ⟨hu',hv'⟩ := inside h' ht'
  have he : e ∈ Icc 0 ip.e_safe := ⟨h.he.1.le,h.he.2.le.trans S.hsafe⟩
  have hd : 0 ≤ distance r r' t := le_max_of_le_left (norm_nonneg _)
  refine ⟨(ip.hF_lip n e he _ _ _ _ hu hv hu' hv').trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hd),?_⟩
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos h.he.1]
  exact (mul_le_mul_of_nonneg_left (ip.hG_lip n e he _ _ _ _ hu hv hu' hv') he.1).trans
    (le_trans (mul_assoc _ _ _).symm.le (mul_le_mul_of_nonneg_right (le_max_right _ _) hd))

end FoldExit.Accuracy
