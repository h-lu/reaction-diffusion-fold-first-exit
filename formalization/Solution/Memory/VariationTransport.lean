module

public import Solution.Memory.ShortTransport

@[expose] public section

/-! # Homogeneous transport of a difference of finite parts -/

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

def variationGap (ip : IncomingParams p) (z : Contact) (W W' : ℝ → X) (r : ℝ) :=
  variationSource ip 0 z W r-variationSource ip 0 z W' r

lemma gap_apply (ip : IncomingParams p) (z : Contact) (W W' : ℝ → X) (r : ℝ) :
    variationGap ip z W W' r =
      fderiv ℝ (slow p 0 (buildChart ip.rp.fc 0)) (z.path r) (W r-W' r) := by
  rw [variationGap,variationSource,variationSource,add_sub_add_right_eq_sub,map_sub]

lemma gap_limit (h : x.2 = x'.2)
    (hy : FirstCorrection ip m 0 x y W w) (hy' : FirstCorrection ip m 0 x' y' W' w') :
    let z := contact p 0 m x
    Tendsto (fun r => W (z.T-r)-W' (z.T-r)) (𝓝[>] (0:ℝ)) (𝓝 (w-w')) := by
  intro z
  have h₁ := hy.limit
  have h₂ := hy'.limit
  have he : contact p 0 m x' = contact p 0 m x := by unfold contact; rw [h]
  rw [he] at h₂
  simpa only [sub_sub_sub_cancel_right] using h₁.sub h₂

lemma gap_path (h : x.2 = x'.2)
    (hy : FirstCorrection ip m 0 x y W w) (hy' : FirstCorrection ip m 0 x' y' W' w') :
    let z := contact p 0 m x
    ∀ t ∈ Ico (0:ℝ) z.T, mild p 0 1 0 (Icc 0 t) (recordDiff p m x x' y y')
      (variationGap ip z W W') (fun r => W r-W' r) := by
  intro z t ht
  have h₂ := hy'.equation
  have he : contact p 0 m x' = z := by unfold z contact; rw [h]
  rw [he] at h₂
  have hs : Icc (0:ℝ) t ⊆ Ico 0 z.T := fun _ hr => ⟨hr.1,hr.2.trans_lt ht.2⟩
  exact Incoming.mild_sub (mild_mono hy.equation hs) (mild_mono h₂ hs)

lemma slow_avg (hL : 0 < p.L) (hc : chartOK p 0 g B)
    (hon : onLower p 0 g v) (hp : 0 < g.height v) (i : X) :
    avg (fderiv ℝ (slow p 0 g) v i) = 0 := by
  have hs := ((slow_twice hL hc hon hp).differentiableAt (by norm_num)).hasFDerivAt
  have he : avgCLM ∘ slow p 0 g = fun _ => (-1:ℝ) := funext fun _ => avg_G _ _ _ _ _
  have hd := avgCLM.hasFDerivAt.comp v hs
  rw [he] at hd
  exact congrArg (fun A : X →L[ℝ] ℝ => A i) (hd.unique (hasFDerivAt_const _ _))

lemma transported_avg (hT : 0 < T) (hi : avg ξ = 0)
    (hm : ∀ t ∈ Ico (0:ℝ) T, mild p 0 1 0 (Icc 0 t) ξ W y)
    (hy : Tendsto (fun r => y (T-r)) (𝓝[>] (0:ℝ)) (𝓝 v))
    (hs : ∀ r ∈ Ico (0:ℝ) T, avg (W r) = 0) : avg v = 0 := by
  have hv := avgCLM.continuous.continuousAt.tendsto.comp hy
  refine tendsto_nhds_unique_of_eventuallyEq hv tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with d hd
  have ht : T-d ∈ Ico (0:ℝ) T := ⟨sub_nonneg.mpr hd.2.le,sub_lt_self _ hd.1⟩
  have hf := avg_mild zero_le_one ht.1 (right_mem_Icc.mpr ht.1) (hm _ ht)
  rw [hi,zero_add] at hf
  have he : (∫ r in (0:ℝ)..T-d, avg (W r)) = ∫ _r in (0:ℝ)..T-d, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht.1] at hr
    exact hs r ⟨hr.1,hr.2.trans_lt ht.2⟩
  rw [he,intervalIntegral.integral_zero] at hf
  exact hf

lemma gap_avg (L : LayerBox ip B m E) (hx : x ∈ ball p B)
    (h : x.2 = x'.2) (H : LinearFeedback p)
    (hy : FirstCorrection ip m 0 x y W w) (hy' : FirstCorrection ip m 0 x' y' W' w') :
    avg (w-w') = 0 := by
  have hc := L.window.charts 0
  rw [L.window.graph] at hc
  have hr := (L.window.entry 0 x hx (E/2) ⟨half_pos L.window.hE,half_lt_self L.window.hE⟩).red.red
  refine transported_avg hr.1 (initial_avg H h hy hy') (gap_path h hy hy')
    (gap_limit h hy hy') ?_
  intro r ha
  rw [gap_apply]
  exact slow_avg H.length hc (hr.2.2.1 _ (Ico_subset_Icc_self ha)) (hr.2.2.2.2.1 _ ha) _

end FoldExit.Memory
