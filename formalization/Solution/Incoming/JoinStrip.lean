module

public import Solution.Incoming.LagEstimates
public import Solution.Incoming.ReducedWindow
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Joining initial relaxation to the lag interval

Use the switch εs = b/4. At this time even the initial exponential
contributes only O(ε), with a constant depending on the fixed level b.
-/

noncomputable section
open Set Filter Topology
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

lemma lag_by_distance {p : Model} (ip : IncomingParams p) (n : ℕ) (u v : X)
    (hv : ‖v‖ < ip.R_inc) :
    let g := buildChart ip.rp.fc n
    |avg u - g.low v| ≤ ‖u - g.lower v‖ := by
  intro g
  have hR : ‖v‖ < ip.rp.fc.fb.gp.R_g := by
    linarith only [hv, ip.hR_inc_le_V, ip.rp.hV_red_le_Vc, ip.rp.fc.hV_eq,
      ip.rp.fc.fb.hV₀_pos, ip.rp.fc.fb.hV₀_le, ip.rp.fc.fb.gp.hV_le_R]
  have heq : avg (g.lower v) = g.low v :=
    avg_graphU ip.rp.fc.fb.hL ip.rp.fc.fb.gp n (g.low v) hR
  have h : |avg u - avg (g.lower v)| ≤ ‖u - g.lower v‖ :=
    lp.norm_apply_le_norm (by simp) (u - g.lower v) 0
  rwa [heq] at h

lemma transverse_by_distance {p : Model} (ip : IncomingParams p) (n : ℕ) (u v : X)
    (hv : ‖v‖ < ip.R_inc) :
    let g := buildChart ip.rp.fc n
    ‖u - g.U (avg u) v‖ ≤ 3 * ‖u - g.lower v‖ := by
  intro g
  have h := (chart_U_lip_mean ip n hv (avg u) (g.low v)).trans
    (mul_le_mul_of_nonneg_left (lag_by_distance ip n u v hv) (by norm_num))
  have h' : ‖g.U (avg u) v - g.lower v‖ ≤ 5 / 4 * ‖u - g.lower v‖ := h
  rw [norm_sub_rev] at h'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g.lower v) _).trans
    (by linarith only [h',norm_nonneg (u - g.lower v)])

lemma strip_exp_small {b e s c w : ℝ} (hb : 0 < b) (he : 0 < e) (hc : 0 ≤ c)
    (hs : e*s = b/4) (hw : w ≤ c*Real.sqrt b) :
    Real.exp (-Real.sqrt b * s) * w ≤ (4*c/b)*e := by
  have h := Real.add_one_le_exp (Real.sqrt b * s)
  rw [neg_mul, Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
  calc
    w ≤ c * Real.sqrt b := hw
    _ = (4*c/b)*e * (Real.sqrt b*s) := by
      rw [show (4*c/b)*e * (Real.sqrt b*s) = (4*c/b)*Real.sqrt b * (e*s) by ring, hs]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)

/-- Data for applying the initial strip estimates. Its time endpoint is
arbitrary up to εt = b/2. -/
structure StripData {p : Model} (ip : IncomingParams p) (D : LagBall ip)
    (b : ℝ) where
  R : ℝ
  E : ℝ
  a : ℝ
  c : ℝ
  W : ℝ
  V : ℝ
  I : ℝ
  Y : ℝ
  hR : 0 < R
  hRD : R ≤ D.R
  hE : 0 < E
  hsafe : E ≤ ip.e_safe
  ha : 0 < a
  hc : 0 < c
  hW : 0 < W
  hV : 0 < V
  hI : 0 < I
  hY : 0 < Y
  strip : ∀ (n : ℕ) {e t σ : ℝ} {u₀ w : X} {u v : ℝ → X} {z : Contact},
    ReducedWindow ip D n b c σ z w → e ∈ Ioo 0 E → 0 < t → e*t ≤ b/2 →
    mild p n 1 0 (Icc 0 t) u₀ (fun x => F p n e (u x) (v x)) u →
    mild p n e 0 (Icc 0 t) (proj n w) (fun x => e • G p n e (u x) (v x)) v →
    ‖u₀ - (buildChart ip.rp.fc n).lower (proj n w)‖ ≤ a * Real.sqrt b →
    ∀ x ∈ Icc 0 t, let g := buildChart ip.rp.fc n
      onLower p n g (v x) ∧ b/4 ≤ g.height (v x) ∧
      ‖u x - g.lower (v x)‖ ≤ Real.exp (-Real.sqrt b * x) *
        ‖u₀ - g.lower (proj n w)‖ + W*e ∧ ‖v x - z.path (e*x)‖ ≤ V*e
  join : ∀ (n : ℕ) {e s t σ : ℝ} {u₀ w : X} {u v : ℝ → X} {z : Contact},
    ReducedWindow ip D n b c σ z w → e ∈ Ioo 0 E → e*s = b/4 → s ≤ t → e*t ≤ 2*b →
    mild p n 1 0 (Icc 0 t) u₀ (fun x => F p n e (u x) (v x)) u →
    mild p n e 0 (Icc 0 t) (proj n w) (fun x => e • G p n e (u x) (v x)) v →
    (∀ x ∈ Icc 0 t, ‖u x‖ < R ∧ ‖v x‖ < R) →
    ‖u₀ - (buildChart ip.rp.fc n).lower (proj n w)‖ ≤ a * Real.sqrt b →
    LagRun ip D n b e s t I Y z u v

theorem exists_strip_data {p : Model} (ip : IncomingParams p) (ha : admissible p)
    (D : LagBall ip) :
    ∃ R > (0:ℝ), ∃ b₃ > (0:ℝ), b₃ ≤ ip.rp.b_max ∧
      ∀ b ∈ Ioo 0 b₃, ∃ S : StripData ip D b, S.R = R := by
  obtain ⟨rv, hrv, hrvi, ev, hev, hevi, CV, hCV, hvslow⟩ := norm_V_slow_of_coupled ip ha
  let R := min rv D.R
  have hR : 0 < R := lt_min hrv D.hR
  have hRD : R ≤ D.R := min_le_right _ _
  obtain ⟨b₃,hb₃,hbmax,a,ha0,c,hc,M,hM,hstrip⟩ :=
    strip_bounds_bootstrap ip ha hR (hRD.trans D.hinc)
  refine ⟨R,hR,b₃,hb₃,hbmax,?_⟩
  intro b hb
  have hbp := hb.1
  have hbm := hb.2.trans_le hbmax
  have hsb := Real.sqrt_pos.mpr hbp
  have hcf := ip.hC_Fe_pos
  have hcg := ip.hC_Ge_pos
  have hg := ip.hL_G_e_ge
  let W := (ip.C_Fe + M / Real.sqrt b) / Real.sqrt b
  let l := ip.rp.C_slow_L / Real.sqrt (b/4)
  let V := Real.exp (l * (b/2)) *
    ((b/2) * (ip.C_Ge + ip.L_G_e*W) + (ip.L_G_e / Real.sqrt b) * (a * Real.sqrt b))
  have hW : 0 < W := by dsimp only [W]; positivity
  have hV : 0 < V := by dsimp only [V]; positivity
  obtain ⟨es,hes,hesi,hspec⟩ := hstrip b hb
  let E := min es (min ev (b/8))
  have hE : 0 < E := lt_min hes (lt_min hev (by positivity))
  have hevs : E ≤ ev := (min_le_right _ _).trans (min_le_left _ _)
  let I := 4*a/b + W + V
  have hI : 0 < I := by dsimp only [I]; positivity
  let Y := max (3*I) (2*((5/4:ℝ)*ip.C_Fe + ip.rp.fc.fb.gp.C_v*CV*(1+4/b))/μ p 1)
  have hY : 0 < Y := lt_of_lt_of_le (by positivity : (0:ℝ)<3*I) (le_max_left _ _)
  refine ⟨⟨R,E,a,c,W,V,I,Y,hR,hRD,hE,hevs.trans hevi,ha0,hc,hW,hV,hI,hY,?_,?_⟩,rfl⟩
  · intro n e t σ u₀ w u v z hz he ht ht' hu hv hinit x hx g
    have hred := reduced_project_input hz.red
    obtain ⟨_,_,_,hon,hh,_,_,_,_,hfast,hslow⟩ := hspec n hred (by linarith only [hz.lo,hbp])
      hz.strip ⟨he.1,he.2.trans_le (min_le_left _ _)⟩ ht ht' hu hv hinit x hx
    exact ⟨hon,hh,hfast,hslow⟩
  · intro n e s t σ u₀ w u v z hz he hs hst het hu hv hbd hinit
    have he0 := he.1
    have he' : e ∈ Ioo 0 ev := ⟨he0,he.2.trans_le hevs⟩
    have h8 : e < b/8 := he.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hs2 : 2 ≤ s := (mul_le_mul_iff_right₀ he0).mp (by linarith only [hs,h8])
    have hs0 : 0 < s := by linarith only [hs2]
    have hred := reduced_project_input hz.red
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hst
    obtain ⟨_,_,_,_,_,_,_,_,_,hfs,hvs⟩ := hspec n hred (by linarith only [hz.lo,hbp])
      hz.strip ⟨he0,he.2.trans_le (min_le_left _ _)⟩ hs0 (by linarith only [hs,hbp])
      (mild_mono hu hsub) (mild_mono hv hsub) hinit s (right_mem_Icc.mpr hs0.le)
    let g := buildChart ip.rp.fc n
    have hi : ‖u s - g.lower (v s)‖ ≤ I*e := by
      have h := strip_exp_small hbp he0 ha0.le hs hinit
      change _ ≤ Real.exp _ * _ + W*e at hfs
      dsimp only [I]
      linarith only [hfs,h,mul_nonneg hV.le he0.le]
    have hvsi := (hbd s ⟨hs0.le,hst⟩).2.trans_le (hRD.trans D.hinc)
    have hy₀ := (transverse_by_distance ip n (u s) (v s) hvsi).trans
      ((mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 3)).trans_eq (mul_assoc 3 I e).symm)
    have hsmall := fun x (hx : x ∈ Icc 0 t) =>
      And.intro ((hbd x hx).1.trans_le hRD) ((hbd x hx).2.trans_le hRD)
    have ha' : ∀ x ∈ Icc s t, |avg (u x)| < D.R := fun x hx =>
      (lp.norm_apply_le_norm (by simp) _ 0).trans_lt (hsmall x ⟨hs0.le.trans hx.1,hx.2⟩).1
    have hAg : D.R ≤ ip.rp.fc.fb.gp.A_g := by
      linarith only [D.hinc,ip.hR_inc_le_A,ip.rp.hA_red_le_Ac,ip.rp.fc.hA_eq,
        ip.rp.fc.fb.hA₀_pos,ip.rp.fc.fb.hA₀_le]
    have hy := y_transverse_bound ip hbp hrv hrvi hev hevi hCV hvslow he' hs2 hs.ge hst
      (by linarith only [het,hbm]) (by positivity : 0 ≤ 3*I) hu hv
      (fun x hx => ⟨(hbd x hx).1.trans_le (min_le_left _ _),(hbd x hx).2.trans_le (min_le_left _ _)⟩)
      (fun x hx => (ha' x hx).trans_le hAg)
      (fun x hx => D.graph n (ha' x hx) (hsmall x ⟨hs0.le.trans hx.1,hx.2⟩).2) hy₀
    refine ⟨⟨he0,he'.2.le.trans hevi⟩,hs0,hst,hs.ge,?_,?_,?_,?_,hsmall,hy,
      (lag_by_distance ip n (u s) (v s) hvsi).trans hi,?_⟩
    · linarith only [hz.hi,hs,hbm,ip.rp.hb_max_V,ip.rp.hV_red_le_half,hbp]
    · rwa [hu.1]
    · rwa [hv.1]
    · rw [hz.red.2.1.1]; exact hz.red.2.1
    · have hVI : V ≤ I := le_add_of_nonneg_left (by positivity)
      exact hvs.trans (mul_le_mul_of_nonneg_right hVI he0.le)

end FoldExit.Incoming
