module

public import Solution.Incoming.EnergyLayer
public import Solution.Incoming.FrozenMemory

@[expose] public section

/-! # A time window and data radii for the initial layer

The cutoff is chosen before the rank, both data fields and the
perturbation parameter. Only the fixed levels enter the separation
condition.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {b ρ δ : ℝ}
    {S : StripData ip D b} {J : LagRates}

def trackingCut (S : StripData ip D b) (J : LagRates) (ρ : ℝ) :=
  let C := lagConstants ip D J S.hI.le S.hY.le
  max C.M (4*C.K/ρ)

structure LayerScale (S : StripData ip D b) (J : LagRates) (ρ δ : ℝ) where
  r : ℝ
  d : ℝ
  hr : 0 < r
  hd : 0 < d
  small : r ≤ ip.R_inc/8
  time : d ≤ b/4
  slow : d + d*slowSize ip ≤ r
  width : S.W*d ≤ r
  separate : ∀ e ∈ Ioo 0 d, trackingCut S J ρ * η e ^ 2 < b/4
  localize : ∀ (a : ℝ) (u : X), ‖u‖ < ip.R_inc → ‖u - flat a‖ ≤ 4*r → NearField ip a δ u
  initial : ∀ (n : ℕ) {u v : X}, ‖u - flat (center p b)‖ ≤ d →
    ‖v - flat b‖ ≤ d → ‖v‖ < ip.R_inc → onLower p n (buildChart ip.rp.fc n) v →
      ‖u - (buildChart ip.rp.fc n).lower v‖ ≤ r
  graph : ∀ (n : ℕ) {v : X}, ‖v - flat b‖ ≤ d+d*slowSize ip → ‖v‖ < ip.R_inc →
    onLower p n (buildChart ip.rp.fc n) v →
    ‖(buildChart ip.rp.fc n).lower v - flat (center p b)‖ ≤ r

lemma layer_scale (S : StripData ip D b) (J : LagRates) (ρ : ℝ)
    (hb : b ∈ Ioo 0 ip.rp.b_max) (hb' : b < ip.R_inc)
    (hδ : 0 < δ) : Nonempty (LayerScale S J ρ δ) := by
  obtain ⟨R,hR,hloc⟩ := nearField_radius ip hδ
  let r := min (ip.R_inc/8) (R/4)
  have hr : 0 < r := by dsimp only [r]; have := ip.hR_inc_pos; positivity
  obtain ⟨d₀,hd₀,hi⟩ := initial_radius ip hb hb' hr
  have hG := slowSize_pos ip
  have hW := S.hW
  have ht : Tendsto (fun e => trackingCut S J ρ * η e ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using
      (eta_at_zero.pow 2).const_mul (trackingCut S J ρ)
  have hp : 0 < b := hb.1
  have hq : 0 < b/4 := by positivity
  obtain ⟨d₁,hd₁,hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hq).mp
    (ht.eventually (gt_mem_nhds hq))
  change 0 < d₁ at hd₁
  let d := min (min d₁ (b/4)) (min (r/S.W) (min r d₀/(1+slowSize ip)))
  have hd : 0 < d := by dsimp only [d]; positivity
  have h1 : d ≤ d₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : S.W*d ≤ r := (le_div_iff₀' hW).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : d + d*slowSize ip ≤ min r d₀ := by
    have hh := (le_div_iff₀ (by positivity : 0 < 1+slowSize ip)).mp
      (show d ≤ min r d₀/(1+slowSize ip) from (min_le_right _ _).trans (min_le_right _ _))
    rwa [mul_add,mul_one] at hh
  have h4 := h3.trans (min_le_right _ _)
  have h5 := (le_add_of_nonneg_right (mul_nonneg hd.le hG.le)).trans h4
  refine ⟨⟨r,d,hr,hd,min_le_left _ _,(min_le_left _ _).trans (min_le_right _ _),
    h3.trans (min_le_left _ _),h2,fun e he => hs ⟨he.1,he.2.trans_le h1⟩,?_,?_,?_⟩⟩
  · intro a u hu hu'
    exact hloc a u hu (hu'.trans (by linarith only [show r ≤ R/4 from min_le_right _ _]))
  · intro n u v hu hv hv' hon
    exact hi n (hu.trans h5) (hv.trans h5) hv' hon
  · intro n v hv hv' hon
    rw [norm_sub_rev]
    exact hi n (by rw [sub_self,norm_zero]; exact hd₀.le) (hv.trans h4) hv' hon

lemma mild_slow_flat {n : ℕ} {e T t : ℝ} {w : X} {u v : ℝ → X} (he : e ∈ Icc 0 ip.e_safe)
    (hm : mild p n e 0 (Icc 0 T) w (fun s => e • G p n e (u s) (v s)) v)
    (hbd : ∀ s ∈ Icc 0 T, ‖u s‖ < ip.R_inc ∧ ‖v s‖ < ip.R_inc)
    (ht : t ∈ Icc 0 T) :
    ‖v t - flat b‖ ≤ ‖w-flat b‖ + e*t*slowSize ip := by
  have heq := (hm.2.2 t ht).2.2
  rw [sub_zero] at heq
  rw [heq,add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := heat_difference p (mul_nonneg he.1 ht.1) w (flat b)
    rwa [heat_flat p (mul_nonneg he.1 ht.1)] at h
  calc
    _ ≤ ∫ _s in (0:ℝ)..t, e*slowSize ip := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ ?_) intervalIntegrable_const
      intro s hs
      refine (norm_heat_le p (mul_nonneg he.1 (sub_nonneg.mpr hs.2)) _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he.1]
      obtain ⟨hu,hv⟩ := hbd s ⟨hs.1.le,hs.2.trans ht.2⟩
      exact mul_le_mul_of_nonneg_left (slowSize_bound ip n he hu hv) he.1
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]; ring

end FoldExit.Incoming
