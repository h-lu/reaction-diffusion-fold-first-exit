module

public import Solution.Incoming.Entrance
public import Solution.Incoming.LagScales

@[expose] public section

/-! # A common entrance neighborhood for the reduced path

Uniqueness allows us to use the reduced existence estimate with an
arbitrarily small auxiliary section. Only its fluctuation bound is used.
The reduced exit and all section evaluations still use the prescribed ρ.
-/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

lemma reduced_avg {p : Model} {n : ℕ} {g : Chart} {z : Contact} {w : X}
    (hz : reduced p n g z w) {θ : ℝ} (hθ : θ ∈ Icc 0 z.T) :
    avg (z.path θ) = avg w - θ := by
  rw [avg_mild zero_le_one hθ.1 hθ hz.2.1, avg_project]
  simp only [slow, avg_G, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma reduced_velocity_projected {p : Model} {n : ℕ} {g : Chart} {v V : X}
    (hv : proj n v = v) (hl : lap p v (V - slow p n g v)) : proj n V = V := by
  ext j
  rw [proj_apply]
  split
  · rfl
  · next hj =>
    have hj0 : j ≠ 0 := by
      rintro rfl
      exact hj (Nat.eq_zero_or_pos n)
    have hvj : v j = 0 := by rw [← hv, proj_apply, ite_eq_right hj]
    have h := hl j
    simp only [lp.coeFn_sub, Pi.sub_apply, slow, G, lp.coeFn_add, Pi.add_apply, flat_apply,
      proj_apply, ite_eq_right hj, ite_eq_right hj0, hvj, mul_zero, add_zero, sub_zero] at h
    exact h.symm

lemma reduced_proj_velocity {p : Model} {n : ℕ} {g : Chart} {z : Contact} {w : X}
    (hz : reduced p n g z w) : proj n z.V = z.V :=
  reduced_velocity_projected (hz.2.2.1 _ (right_mem_Icc.mpr hz.1.le)).1.1 hz.2.2.2.2.2.2.1

lemma reduced_project_input {p : Model} {n : ℕ} {g : Chart} {z : Contact} {w : X}
    (hz : reduced p n g z w) : reduced p n g z (proj n w) := by
  unfold reduced
  rw [proj_idem]
  exact hz

lemma small_reduced_fluct {p : Model} (rp : ReducedParams p) {B : Box}
    (hb : B.b ∈ Ioo 0 rp.b_max) (hρ : 0 < B.ρ)
    (hA : max B.ρ (2 * Real.sqrt B.b) < rp.fc.A_c)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ d > (0:ℝ), d ≤ d_red rp B.b B.ρ ∧
    ∀ n : ℕ, ∀ w : X, avg w = B.b → ‖w - flat B.b‖ < d →
      ∀ θ ∈ Icc 0 (buildContact rp B n w).T, ‖Q ((buildContact rp B n w).path θ)‖ < σ := by
  let B' : Box := ⟨B.b, min B.ρ (σ/2), B.r, B.δ⟩
  have hρ' : 0 < B'.ρ := lt_min hρ (half_pos hσ)
  have hA' : max B'.ρ (2 * Real.sqrt B'.b) < rp.fc.A_c :=
    (max_le_max (min_le_left _ _) le_rfl).trans_lt hA
  have hCf : 0 < rp.C_f := by
    rw [rp.hC_f_eq]
    have := rp.fc.fb.hC_a0_pos
    have := rp.fc.fb.hC_z_pos
    positivity
  have hd' : d_red rp B'.b B'.ρ ≤ σ/2 := by
    have hd : d_red rp B'.b B'.ρ ≤ B'.ρ / (3 * rp.C_f + 1) := min_le_right _ _
    exact hd.trans ((div_le_self hρ'.le (by linarith only [hCf])).trans (min_le_right _ _))
  refine ⟨min (d_red rp B.b B.ρ) (d_red rp B'.b B'.ρ),
    lt_min (d_red_pos rp hb.1 hρ) (d_red_pos rp hb.1 hρ'), min_le_left _ _, ?_⟩
  intro n w hav hw θ hθ
  have hB : B.b < rp.fc.V_c := by linarith only [hb.2,rp.hb_max_Vc,rp.fc.hV_pos]
  have hz := reduced_buildContact rp n hb hρ hA hav (hw.trans_le (min_le_left _ _))
  have hw' := hw.trans_le (min_le_right _ _)
  have hz' := reduced_buildContact rp (B := B') n hb hρ' hA' hav hw'
  obtain ⟨heq,hpaths,_⟩ := reduced_unique rp.fc.fb.hL (chartOK_buildChart rp.fc n hA hB) hz hz'
  rw [hpaths θ hθ]
  rw [heq] at hθ
  exact (norm_Q_buildContact_le rp (B := B') n hb hρ' hA' hav hw' θ hθ).trans_lt
    (by linarith only [hd',hσ])

lemma low_zero {p : Model} (rp : ReducedParams p) (n : ℕ) :
    let g := buildChart rp.fc n
    onLower p n g 0 ∧ g.low 0 = 0 := by
  intro g
  have hc := chartOK_buildChart rp.fc n (B := ⟨0,0,0,0⟩) (by simp [rp.fc.hA_pos]) rp.fc.hV_pos
  have hq : Q 0 = 0 := by ext j; simp [Q_apply]
  have hin : inside n g 0 := by
    refine ⟨by ext j; simp [proj_apply], by rw [norm_zero]; exact rp.fc.hV_pos, ?_⟩
    rw [hq,norm_zero]; exact rp.fc.hZ_pos
  have hf : g.fold (Q 0) = 0 := by rw [hq]; exact hc.2.2.2.1
  have ha : |(0:ℝ)| < g.A := by rw [abs_zero]; exact rp.fc.hA_pos
  have hsp : speed p n g 0 0 = 0 := by
    apply (hc.2.2.2.2.2.2 0 hin 0 ha).2.1.mpr
    rw [hq, hc.2.2.2.2.1]; rfl
  exact (branch_buildChart rp.fc n _ hin _ ha hf.ge hsp).symm

lemma low_from_norm {p : Model} (rp : ReducedParams p) (n : ℕ) {v : X}
    (hon : onLower p n (buildChart rp.fc n) v) :
    |(buildChart rp.fc n).low v| ≤ Real.sqrt (12/5 * (1 + 2*rp.fc.fb.C_z)) * Real.sqrt ‖v‖ := by
  obtain ⟨h0,hl⟩ := low_zero rp n
  simpa only [hl,sub_zero] using low_holder_half rp.fc n hon h0

/-- Uniform input conditions used by the short strip and by the slow
bootstrap. The auxiliary radius σ can be as small as needed. -/
structure ReducedWindow {p : Model} (ip : IncomingParams p) (D : LagBall ip)
    (n : ℕ) (b c σ : ℝ) (z : Contact) (w : X) : Prop where
  red : reduced p n (buildChart ip.rp.fc n) z w
  lo : 3*b/4 ≤ z.T
  hi : z.T ≤ 2*b
  small : ‖w‖ < ip.rp.V_red
  path : ∀ θ ∈ Icc 0 z.T,
    ‖z.path θ‖ < D.R ∧ |(buildChart ip.rp.fc n).low (z.path θ)| < D.R/2
  fluct : ∀ θ ∈ Icc 0 z.T, ‖Q (z.path θ)‖ < σ
  strip : ∀ θ ∈ Icc 0 (b/2),
    let g := buildChart ip.rp.fc n
    onLower p n g (z.path θ) ∧ (3/8:ℝ)*b ≤ g.height (z.path θ) ∧
    ‖z.path θ‖ < ip.rp.V_red/2 ∧ ‖Q (z.path θ)‖ < min (c*b) (ip.rp.Z_red/2) ∧
    |g.low (z.path θ)| < ip.rp.A_red/2 ∧
    avg (z.path θ) ∈ Icc ((1/2:ℝ)*b) ((11/10:ℝ)*b)

theorem reduced_window {p : Model} (ip : IncomingParams p) (D : LagBall ip) :
    ∃ b₂ > (0:ℝ), b₂ ≤ ip.rp.b_max ∧
    ∀ {B : Box}, B.b ∈ Ioo 0 b₂ → 0 < B.ρ →
      max B.ρ (2*Real.sqrt B.b) < ip.rp.fc.A_c →
      ∀ c > (0:ℝ), ∀ σ > (0:ℝ), ∃ d > (0:ℝ), d ≤ d_red ip.rp B.b B.ρ ∧
        ∀ n : ℕ, ∀ w : X, avg w = B.b → ‖w - flat B.b‖ < d →
          ReducedWindow ip D n B.b c σ (buildContact ip.rp B n w) w := by
  let rp := ip.rp
  let H := 1 + 2*rp.fc.fb.C_z
  let U := Real.sqrt (12/5 * H)
  have hH : 0 < H := by dsimp only [H]; have := rp.fc.fb.hC_z_pos; positivity
  have hU : 0 < U := by dsimp only [U]; positivity
  have hR := D.hR
  let b₂ := min rp.b_max (min (D.R/2) ((D.R/2 / U)^2 / 2))
  have hb₂ : 0 < b₂ := by dsimp only [b₂]; have := rp.hb_max_pos; positivity
  refine ⟨b₂,hb₂,min_le_left _ _,?_⟩
  intro B hb hρ hA c hc σ hσ
  have hbp := hb.1
  have hbmax : B.b < rp.b_max := hb.2.trans_le (min_le_left _ _)
  have hbR : 2*B.b < D.R := by
    have h : B.b < D.R/2 := hb.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h]
  have hbV : 2*B.b < rp.V_red/2 := by linarith only [hbmax,rp.hb_max_V]
  have hbU : U * Real.sqrt (2*B.b) < D.R/2 := by
    have h : B.b < (D.R/2 / U)^2 / 2 := hb.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [← lt_div_iff₀' hU]
    exact (Real.sqrt_lt_sqrt (by positivity) (show 2*B.b < (D.R/2 / U)^2 by linarith only [h])).trans_eq
      (Real.sqrt_sq (by positivity))
  let q₀ := min (min σ B.b) (min (min (c*B.b) (rp.Z_red/2)) (B.b/8 / H))
  have hq₀ : 0 < q₀ := by dsimp only [q₀]; have := rp.hZ_red_pos; positivity
  have hbm : B.b ∈ Ioo 0 rp.b_max := ⟨hbp,hbmax⟩
  obtain ⟨d,hd,hdr,hfl⟩ := small_reduced_fluct rp hbm hρ hA hq₀
  refine ⟨min d B.b, lt_min hd hbp, (min_le_left _ _).trans hdr, ?_⟩
  intro n w hav hw
  let z := buildContact rp B n w
  let g := buildChart rp.fc n
  have hwd := hw.trans_le (min_le_left _ _)
  have hz := reduced_buildContact rp n hbm hρ hA hav (hwd.trans_le hdr)
  have hsimple := simple_buildContact rp n hbm hρ hA hav (hwd.trans_le hdr)
  have hc0 := chartOK_buildChart rp.fc n hA (by linarith only [hbmax,rp.hb_max_Vc,rp.fc.hV_pos])
  have hT : z.T ≤ 2*B.b := hsimple.2.1.le
  have hQ : ∀ θ ∈ Icc 0 z.T, ‖Q (z.path θ)‖ < q₀ := hfl n w hav hwd
  have havg : ∀ θ ∈ Icc 0 z.T, avg (z.path θ) = B.b - θ := fun θ hθ => by
    rw [reduced_avg hz hθ,hav]
  have hmin : ∀ θ ∈ Icc 0 z.T, |avg (z.path θ) - g.height (z.path θ)| ≤ B.b/8 := by
    intro θ hθ
    have h1 := hgt_min_lipschitz rp.fc n (hz.2.2.1 θ hθ).1.2.2
      (show ‖(0:X)‖ < rp.fc.Z_c by rw [norm_zero]; exact rp.fc.hZ_pos)
    rw [hc0.2.2.2.1,hc0.2.2.2.2.1,sub_zero,sub_zero] at h1
    have h2 : ‖Q (z.path θ)‖ ≤ B.b/8 / H :=
      (hQ θ hθ).le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h3 := (le_div_iff₀' hH).mp h2
    rw [Chart.height,sub_sub_cancel]
    refine h1.trans ?_
    dsimp only [H] at h3
    linarith only [h3,norm_nonneg (Q (z.path θ))]
  have hlo : 3*B.b/4 ≤ z.T := by
    have hθ := right_mem_Icc.mpr hz.1.le
    have h := hmin z.T hθ
    have he : g.height (z.path z.T) = 0 := hz.2.2.2.2.2.1
    rw [he,havg _ hθ] at h
    linarith only [hbp,(abs_le.mp h).2]
  have hnorm : ∀ θ ∈ Icc 0 z.T, ‖z.path θ‖ < 2 * B.b := by
    intro θ hθ
    have h1 : ‖Q (z.path θ)‖ < B.b := (hQ θ hθ).trans_le
      ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : |avg (z.path θ)| ≤ B.b := by
      rw [havg θ hθ,abs_le]
      constructor <;> linarith only [hT,hθ.1,hθ.2]
    exact (norm_mean_fluct _).trans_lt (by linarith only [h1,h2])
  have hpath : ∀ θ ∈ Icc 0 z.T, ‖z.path θ‖ < D.R ∧ |g.low (z.path θ)| < D.R/2 := by
    intro θ hθ
    exact ⟨(hnorm θ hθ).trans hbR, (low_from_norm rp n (hz.2.2.1 θ hθ)).trans_lt
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hnorm θ hθ).le) hU.le).trans_lt hbU)⟩
  have hw0 : ‖w‖ < rp.V_red := by
    have h := norm_add_le (w-flat B.b) (flat B.b)
    rw [sub_add_cancel,Spectral.norm_flat,abs_of_pos hbp] at h
    linarith only [h,hw.trans_le (min_le_right _ _),hbV,hbp]
  refine ⟨hz,hlo,hT,hw0,hpath,fun θ hθ => (hQ θ hθ).trans_le
    ((min_le_left _ _).trans (min_le_left _ _)),?_⟩
  intro θ hθ _
  have hθ' : θ ∈ Icc 0 z.T := ⟨hθ.1, by linarith only [hθ.2,hlo,hbp]⟩
  have hh := (abs_le.mp (hmin θ hθ')).2
  rw [havg θ hθ'] at hh
  refine ⟨hz.2.2.1 _ hθ',by linarith only [hh,hθ.2],(hnorm θ hθ').trans hbV,
    (hQ θ hθ').trans_le ((min_le_right _ _).trans (min_le_left _ _)),
    (hpath θ hθ').2.trans_le (by linarith only [D.hinc,ip.hR_inc_le_A]),?_⟩
  rw [havg θ hθ']
  constructor <;> linarith only [hθ.1,hθ.2,hbp]

end FoldExit.Incoming
