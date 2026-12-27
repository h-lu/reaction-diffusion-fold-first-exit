module

public import Solution.Incoming.LagBootstrap

@[expose] public section

/-! # Uniform constants for the incoming interval

The spatial radius is fixed before choosing the slow mean. The constants
governing the moving root may then depend on that mean, but never on the
projection, the input fields or the perturbation parameter.
-/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

structure LagRates where
  c : ℝ
  A : ℝ
  B : ℝ
  D : ℝ
  δ : ℝ
  hc : 0 < c
  hA : 0 < A
  hB : 0 < B
  hD : 0 < D
  hδ : 0 < δ

/-- Spatial neighborhood and Taylor estimate, uniform in rank. -/
structure LagBall {p : Model} (ip : IncomingParams p) where
  R : ℝ
  L : ℝ
  hR : 0 < R
  hL : 0 < L
  hinc : R ≤ ip.R_inc
  graph : ∀ n : ℕ, ∀ {a : ℝ} {v : X}, |a| < R → ‖v‖ < R →
    ‖(buildChart ip.rp.fc n).U a v‖ < ip.R_inc
  taylor : ∀ n : ℕ, ∀ {a : ℝ} {v : X},
    let g := buildChart ip.rp.fc n
    onLower p n g v → |g.low v| < R → |a| < R → ‖v‖ < R →
    |speed p n g a v - deriv (fun z => speed p n g z v) (g.low v) * (a - g.low v)| ≤
      L * (a - g.low v)^2

/-- The pointwise data used on either side of the slow bootstrap. -/
structure MovingRoot {p : Model} (ip : IncomingParams p) (n : ℕ)
    (z : Contact) (J : LagRates) (r e : ℝ) (u v : X) : Prop where
  lower : onLower p n (buildChart ip.rp.fc n) v
  height : r/8 ≤ (buildChart ip.rp.fc n).height v
  height_upper : (buildChart ip.rp.fc n).height v ≤ 3 * r
  gap : J.c * Real.sqrt r ≤ damping p n (buildChart ip.rp.fc n) v
  linear : let g := buildChart ip.rp.fc n
    |damping p n g v - 2 * Real.sqrt (κ p n g z * ν p n g z * r)| ≤
      J.A * (r + ‖v - z.path (z.T-r)‖ / Real.sqrt r)
  drift : ∀ V : X, proj n V = V → lap p v (V - G p n e u v) →
    let g := buildChart ip.rp.fc n
    |fderiv ℝ g.low v V| ≤ J.D / Real.sqrt r ∧
    |fderiv ℝ g.low v V - Real.sqrt (ν p n g z / κ p n g z) / (2 * Real.sqrt r)| ≤
      J.B * (1 + ‖v - z.path (z.T-r)‖ / r ^ (3 / 2 : ℝ) +
        (‖u - g.lower v‖ + e) / Real.sqrt r)

/-- Neighborhood of an actual reduced orbit and its root estimates.
These data are derived below from the reduced equation. -/
structure RootTube {p : Model} (ip : IncomingParams p) (D : LagBall ip)
    (n : ℕ) (b : ℝ) (z : Contact) (J : LagRates) : Prop where
  k : 1 ≤ 4 * κ p n (buildChart ip.rp.fc n) z
  nu : 0 < ν p n (buildChart ip.rp.fc n) z
  path : ∀ θ ∈ Ico (b/4) z.T, let g := buildChart ip.rp.fc n
    onLower p n g (z.path θ) ∧ ‖z.path θ‖ < D.R ∧ |g.low (z.path θ)| < D.R ∧
    (z.T-θ)/4 ≤ g.height (z.path θ)
  current : ∀ θ ∈ Ico (b/4) z.T, z.T-θ ≤ 1 →
    ∀ {e : ℝ} {u v V : X}, e ∈ Icc 0 ip.e_safe → ‖u‖ < ip.R_inc → ‖v‖ < D.R →
    proj n v = v → ‖v - z.path θ‖ ≤ J.δ * (z.T-θ) →
    proj n V = V → lap p v (V - G p n e u v) →
    |(buildChart ip.rp.fc n).low v| < D.R ∧ MovingRoot ip n z J (z.T-θ) e u v

private lemma lag_graph_radius {p : Model} (ip : IncomingParams p)
    {R : ℝ} (hR : R * (1 + ip.rp.fc.fb.gp.C_v) ≤ ip.R_inc) (hRi : R ≤ ip.R_inc)
    (n : ℕ) {a : ℝ} {v : X} (ha : |a| < R) (hv : ‖v‖ < R) :
    ‖(buildChart ip.rp.fc n).U a v‖ < ip.R_inc := by
  have hvg : ‖v‖ < ip.rp.fc.fb.gp.R_g := by
    linarith only [hv, hRi, ip.hR_inc_le_V, ip.rp.hV_red_le_Vc, ip.rp.fc.hV_eq,
      ip.rp.fc.fb.hV₀_pos, ip.rp.fc.fb.hV₀_le, ip.rp.fc.fb.gp.hV_le_R]
  have hf := (norm_graphFluct_le_Q ip.rp.fc.fb.hL ip.rp.fc.fb.gp n a hvg).trans
    (mul_le_mul_of_nonneg_left ((norm_Q_le v).trans hv.le) ip.rp.fc.fb.gp.hC_v_pos.le)
  refine (norm_add_le (flat a) (graphFluct p ip.rp.fc.fb.hL ip.rp.fc.fb.gp n a v)).trans_lt ?_
  rw [Spectral.norm_flat]
  linarith only [ha, hf, hR]

/-- Supply all root and Taylor bounds at once. The path hypotheses are
the local size and time bounds on a reduced solution. -/
theorem exists_lag_scales {p : Model} (ip : IncomingParams p) (ha : admissible p) :
    ∃ D : LagBall ip, ∃ b₁ > (0 : ℝ), b₁ ≤ ip.rp.b_max ∧
    ∀ b ∈ Ioo 0 b₁, ∃ J : LagRates,
      ∀ n : ℕ, ∀ {w : X} {z : Contact},
        let g := buildChart ip.rp.fc n
        reduced p n g z w → b/2 ≤ z.T → z.T ≤ 2*b → ‖w‖ < ip.rp.V_red →
        (∀ θ ∈ Icc 0 z.T, ‖z.path θ‖ < D.R ∧ |g.low (z.path θ)| < D.R/2) →
        proj n z.V = z.V → RootTube ip D n b z J := by
  obtain ⟨rt, hrt, _, L, hL, ht⟩ := speed_a_taylor_ball ip ha
  obtain ⟨ra, hra, _, ba, hba, hba', hspeed⟩ := rootspeed_coupled ip ha
  obtain ⟨rh, hrh, _, bh, hbh, _, hheight⟩ := reduced_path_strong_and_height ip ha
  have hCv := ip.rp.fc.fb.gp.hC_v_pos
  let R := min (min rt ra) (min rh (ip.R_inc / (1 + ip.rp.fc.fb.gp.C_v)))
  have hR : 0 < R := by have := ip.hR_inc_pos; dsimp only [R]; positivity
  have hRt : R ≤ rt := (min_le_left _ _).trans (min_le_left _ _)
  have hRa : R ≤ ra := (min_le_left _ _).trans (min_le_right _ _)
  have hRh : R ≤ rh := (min_le_right _ _).trans (min_le_left _ _)
  have hRc : R * (1 + ip.rp.fc.fb.gp.C_v) ≤ ip.R_inc :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hRi : R ≤ ip.R_inc := by nlinarith only [hRc, hR, hCv]
  let D : LagBall ip := ⟨R, L, hR, hL, hRi, lag_graph_radius ip hRc hRi,
    by intro n a v g hon hlow ha' hv; exact (ht n (hlow.trans_le hRt) (ha'.trans_le hRt)
      (hv.trans_le hRt)).2 hon.2.2.1⟩
  refine ⟨D, min ba bh, lt_min hba hbh, (min_le_left _ _).trans hba', ?_⟩
  intro b hb
  obtain ⟨A, hA, D₁, hD₁, B, hB, c, hc, _, _, _, _, _, _, δ, hδ, hraw⟩ :=
    hspeed b ⟨hb.1, hb.2.trans_le (min_le_left _ _)⟩
  obtain ⟨_, _, _, _, _, _, hh⟩ := hheight b ⟨hb.1, hb.2.trans_le (min_le_right _ _)⟩
  let H := 1 + 2 * ip.rp.fc.fb.C_z
  let U := Real.sqrt ((12/5 : ℝ) * H)
  have hH : 0 < H := by dsimp only [H]; have := ip.rp.fc.fb.hC_z_pos; positivity
  have hU : 0 < U := by dsimp only [U]; positivity
  let d := min δ (min ((1/8) / H) ((R/2 / U)^2))
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdδ : d ≤ δ := min_le_left _ _
  have hdH : H*d ≤ 1/8 :=
    (le_div_iff₀' hH).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hdU : U * Real.sqrt d ≤ R/2 := by
    rw [← le_div_iff₀' hU]
    exact (Real.sqrt_le_sqrt (show d ≤ (R/2 / U)^2 from
      (min_le_right _ _).trans (min_le_right _ _))).trans_eq (Real.sqrt_sq (by positivity))
  let J : LagRates := ⟨c,A,B,D₁,d,hc,hA,hB,hD₁,hd⟩
  refine ⟨J, ?_⟩
  intro n w z g hz hT hT' hw hpath hp
  have hbounds : ∀ r ≥ R, ∀ θ ∈ Icc 0 z.T, onLower p n g (z.path θ) ∧
      ‖z.path θ‖ < r ∧ ‖Q (z.path θ)‖ < r ∧ |g.low (z.path θ)| < r := by
    intro r hr θ hθ
    have hv := (hpath θ hθ).1.trans_le hr
    exact ⟨hz.2.2.1 θ hθ, hv, (norm_Q_le _).trans_lt hv,
      (hpath θ hθ).2.trans_le ((half_le_self hR.le).trans hr)⟩
  obtain ⟨hk, hν, hcur⟩ := hraw n hz hT hT' hw (hbounds ra hRa) hp
  obtain ⟨_, _, _, _, hs⟩ := hh n hz hT hT' hw (hbounds rh hRh) hp
  have hpath' : ∀ θ ∈ Ico (b/4) z.T, onLower p n g (z.path θ) ∧
      ‖z.path θ‖ < R ∧ |g.low (z.path θ)| < R ∧ (z.T-θ)/4 ≤ g.height (z.path θ) := by
    intro θ hθ
    have h₀ : θ ∈ Icc 0 z.T := ⟨by linarith only [hb.1,hθ.1], hθ.2.le⟩
    obtain ⟨hon,hv,_,hl⟩ := hbounds R le_rfl θ h₀
    obtain ⟨_,_,_,_,_,_,_,hlow,_⟩ := hs θ (Ico_subset_Icc_self hθ)
    exact ⟨hon,hv,hl,by linarith only [hlow]⟩
  refine ⟨by linarith only [hk.1], by linarith only [hν.1], hpath', ?_⟩
  intro θ hθ hr1 e u v V he hu hv hpv hdist hV hlap
  have hr := sub_pos.mpr hθ.2
  have h₀ : θ ∈ Icc 0 z.T := ⟨by linarith only [hb.1,hθ.1], hθ.2.le⟩
  have hvi := hv.trans_le hRi
  obtain ⟨hon,hHlo,hlo⟩ := perturbed_lower ip n hr hr1 hpv hvi hdH hdU hdist
    (hpath' θ hθ).1 (hpath' θ hθ).2.2.2 (hpath θ h₀).2
  have hhere := fun (W : X) (hpW : proj n W = W) (hlW : lap p v (W - G p n e u v)) =>
    hcur θ hθ he hu hon (hv.trans_le hRa) ((norm_Q_le v).trans_lt (hv.trans_le hRa))
      (hlo.trans_le hRa) (hdist.trans (mul_le_mul_of_nonneg_right hdδ hr.le)) hpW hlW
  obtain ⟨_,hHhi,hgap,ha',_⟩ := hhere V hV hlap
  refine ⟨hlo, hon, hHlo, hHhi, hgap, ?_, ?_⟩
  · dsimp only; rw [sub_sub_cancel]; exact ha'
  · intro W hpW hlW
    dsimp only; rw [sub_sub_cancel]
    exact (hhere W hpW hlW).2.2.2.2

end FoldExit.Incoming
