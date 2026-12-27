module

public import Solution.Memory.FiniteTransport

public section

/-! # Heat transport of the mean-free reduced trajectory in the linear feedback case -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Memory
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ} {g : Chart}
    {z : Contact} {x x' : Input} {u u' : Exit} {v w w' : X} {E : ℝ} {F₀ : PassageBox ip B m E}
variable {a b s t r T d c K L M δ ε : ℝ} {y y' W W' : ℝ → X} {ξ ξ' h i : X}
    {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ} {A : OperatorWindow ip}

lemma mean_free (hm : mild p 0 1 0 (Icc 0 T) ξ W y) :
    mild p 0 1 0 (Icc 0 T) (Q ξ) (fun r => Q (W r)) (fun r => Q (y r)) := by
  have hq : ∀ v, QCLM v = Q v := QCLM_eq_Q
  refine ⟨congrArg Q hm.1,?_,?_⟩
  · simp_rw [← hq]
    exact QCLM.continuous.comp_continuousOn hm.2.1
  intro t ht
  obtain ⟨_,hi,he⟩ := hm.2.2 t ht
  have hmap : IntervalIntegrable (fun r => QCLM (heat p (1*(t-r)) (W r))) volume 0 t :=
    ⟨QCLM.integrable_comp hi.1,QCLM.integrable_comp hi.2⟩
  have heq : ∀ r ∈ uIoc (0:ℝ) t, QCLM (heat p (1*(t-r)) (W r)) =
      heat p (1*(t-r)) (Q (W r)) := by
    rw [uIoc_of_le ht.1]
    intro r hr
    rw [hq,one_mul,heat_Q_comm p (sub_nonneg.mpr hr.2)]
  refine ⟨proj_zero _,hmap.congr heq,?_⟩
  dsimp only
  rw [← hq (y t),he,map_add,← QCLM.intervalIntegral_comp_comm hi,hq,
    heat_Q_comm p (by simpa using ht.1 : 0 ≤ 1*(t-0))]
  exact congrArg (_ + ·) (intervalIntegral.integral_congr_ae (ae_of_all _ heq))

lemma slow_fluct (H : LinearFeedback p) (hv : RootField ip 0 v) :
    ‖Q (slow p 0 (buildChart ip.rp.fc 0) v)‖ ≤ ip.rp.fc.fb.gp.C_v * ‖Q v‖ := by
  let g := buildChart ip.rp.fc 0
  have he : Q (slow p 0 g v) = Q (g.fluct (g.low v) v) := by
    rw [slow,H.G_eq]
    ext j
    by_cases hj : j = 0
    · simp only [hj,Q_apply,↓reduceIte]
    simp [Q_apply,flat_apply,hj,Chart.lower,Chart.U]
  rw [he]
  exact (norm_Q_le _).trans (norm_graphFluct_le_Q ip.rp.fc.fb.hL ip.rp.fc.fb.gp 0 _
    hv.graph_radius)

lemma reduced_limit (hm : reduced p 0 g z v) :
    Tendsto (fun d => Q (z.path (z.T-d))) (𝓝[>] (0:ℝ)) (𝓝 (Q z.v)) := by
  have hh : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun d => z.T-d) (𝓝[>] (0:ℝ)) (𝓝[Icc 0 z.T] z.T) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using hh.const_sub z.T,?_⟩
    filter_upwards [Ioo_mem_nhdsGT hm.1] with d hd
    exact ⟨sub_nonneg.mpr hd.2.le,sub_le_self _ hd.1.le⟩
  have hy := (hm.2.1.2.1 _ (right_mem_Icc.mpr hm.1.le)).tendsto.comp ht
  simp_rw [← QCLM_eq_Q]
  exact QCLM.continuous.continuousAt.tendsto.comp hy

end FoldExit.Memory
