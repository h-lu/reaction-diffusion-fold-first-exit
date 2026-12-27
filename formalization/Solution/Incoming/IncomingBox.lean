module

public import Solution.Incoming.TrackingInterval

@[expose] public section

/-! # Uniform choices for the incoming part of Theorem 2.1

The reference box in the choice of the reduced contact contains only
the two levels. Its radii are unused. Both input radii and the parameter
can therefore be decreased after making this choice.
-/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model}

lemma initial_radius (ip : IncomingParams p) {b a : ℝ} (hb : b ∈ Ioo 0 ip.rp.b_max)
    (hb' : b < ip.R_inc) (ha : 0 < a) :
    ∃ d > (0:ℝ), ∀ (n : ℕ) {u v : X}, ‖u - flat (center p b)‖ ≤ d →
      ‖v - flat b‖ ≤ d → ‖v‖ < ip.R_inc →
      onLower p n (buildChart ip.rp.fc n) v →
      ‖u - (buildChart ip.rp.fc n).lower v‖ ≤ a := by
  let A := Real.sqrt (12/5 * (1+2*ip.rp.fc.fb.C_z))
  let H := fun d : ℝ => d + (5/4*(A*Real.sqrt d) + ip.rp.fc.fb.gp.C_v*d)
  obtain ⟨d,hd,h⟩ := small_radius (f := H) (a := a) (by unfold H; fun_prop) (by simpa [H] using ha)
  refine ⟨d,hd,?_⟩
  intro n u v hu hv hvs hon
  refine (initial_lower_distance ip n hb hb' hvs hon (u := u)).trans
    (le_trans ?_ (h d ⟨hd.le,le_rfl⟩).le)
  exact add_le_add hu (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv)
      (Real.sqrt_nonneg _)) (by norm_num)) (mul_le_mul_of_nonneg_left hv ip.rp.fc.fb.gp.hC_v_pos.le))

structure IncomingBox (ip : IncomingParams p) (B : Box) (m : Family) (E : ℝ)
    (D : LagBall ip) (S : StripData ip D B.b) (J : LagRates) (q₀ : ℝ) : Prop where
  hE : 0 < E
  hb : B.b ∈ Ioo 0 ip.rp.b_max
  hρ : 0 < B.ρ
  hq : 0 < q₀
  graph : m.graph = buildChart ip.rp.fc
  red : m.red = buildContact ip.rp ⟨B.b,B.ρ,0,0⟩
  charts : ∀ n, chartOK p n (m.graph n) B
  reducedData : ∃ d > B.δ, ∀ n, ∀ w, avg w = B.b → ‖w-flat B.b‖ < d →
    reduced p n (m.graph n) (m.red n w) w ∧ simple p n (m.graph n) (m.red n w) B (μ p 1/2)
  entry : ∀ n, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 E,
    Entry S J q₀ n e x (contact p n m x) (m.run n e x)

section
variable {ip : IncomingParams p} {B : Box} {m : Family} {E : ℝ} {D : LagBall ip}
  {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}

/-- The only missing condition for realization on this family is
attainment of the actual section by the continuation cutoff. -/
lemma IncomingBox.realizes (h : IncomingBox ip B m E D S J q₀)
    (hh : ∀ n, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 E,
      let u := m.run n e x
      avg (u.u u.t) = B.ρ) : FoldExit.realizes p B m E := by
  obtain ⟨d,hd,hred⟩ := h.reducedData
  refine ⟨h.hE,μ p 1/2,half_pos (mu_pos ip.rp.fc.fb.hL one_pos),d,hd,?_⟩
  intro n
  exact ⟨h.charts n,by rw [h.graph]; exact branch_buildChart ip.rp.fc n,hred n,
    fun x hx e he => (h.entry n x hx e he).stopped.first (hh n x hx e he)⟩

theorem IncomingBox.tracking (h : IncomingBox ip B m E D S J q₀) :
    FoldExit.tracking p B m E := by
  let C := lagConstants ip D J S.hI.le S.hY.le
  refine ⟨max C.M (4*C.K/B.ρ),(one_pos.trans_le C.hM).trans_le (le_max_left _ _),?_⟩
  intro M hM
  refine ⟨trackBound S C B.ρ, trackBound_pos _ _ _,Real.sqrt B.b,Real.sqrt_pos.mpr h.hb.1,?_⟩
  intro n x hx e he z r θ hθ
  rw [h.graph]
  exact (h.entry n x hx e he).tracking C hM hθ
end

private def stoppedChoice (ip : IncomingParams p) (B : Box) (R q₀ : ℝ) (n : ℕ)
    (e : ℝ) (x : Input) : Run := by
  classical
  exact if h : ∃ r, Stopped ip B n e R q₀ x r then h.choose else ⟨0,0,0⟩

private lemma stopped_spec {ip : IncomingParams p} {B : Box} {R q₀ : ℝ} {n : ℕ}
    {e : ℝ} {x : Input} (h : ∃ r, Stopped ip B n e R q₀ x r) :
    Stopped ip B n e R q₀ x (stoppedChoice ip B R q₀ n e x) := by
  classical
  unfold stoppedChoice
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Assemble the estimates at fixed levels. The cutoff is fixed before
either radius is allowed to vary. -/
private theorem incoming_levels (ip : IncomingParams p) (ha : admissible p)
    (D : LagBall ip) {b ρ : ℝ} (hb : b ∈ Ioo 0 ip.rp.b_max) (hρ : 0 < ρ)
    (hA : max ρ (2*Real.sqrt b) < ip.rp.fc.A_c)
    (S : StripData ip D b) (J : LagRates)
    (hlevel : 2*Real.sqrt b + ρ < S.R/4)
    (hleft : ∀ y ∈ Icc (-b) b, 2*b ≤ p.f (-(2*Real.sqrt b),y,0))
    (hred : ∀ q > (0:ℝ), ∃ d > (0:ℝ), d ≤ d_red ip.rp b ρ ∧
        ∀ n : ℕ, ∀ w : X, avg w = b → ‖w - flat b‖ < d →
          ReducedWindow ip D n b S.c q (buildContact ip.rp ⟨b,ρ,0,0⟩ n w) w)
    (htube : ∀ n : ℕ, ∀ {w : X} {z : Contact},
        let g := buildChart ip.rp.fc n
        reduced p n g z w → b/2 ≤ z.T → z.T ≤ 2*b → ‖w‖ < ip.rp.V_red →
        (∀ θ ∈ Icc 0 z.T, ‖z.path θ‖ < D.R ∧ |g.low (z.path θ)| < D.R/2) →
        proj n z.V = z.V → RootTube ip D n b z J) :
    ∃ r₀ > (0:ℝ), ∃ δ₀ > (0:ℝ), ∃ e₀ ∈ Ioo (0:ℝ) 1,
      ∀ r ∈ Ioc 0 r₀, ∀ δ ∈ Ioc 0 δ₀, ∃ (m : Family) (q : ℝ),
        IncomingBox ip ⟨b,ρ,r,δ⟩ m e₀ D S J q := by
  let B₀ : Box := ⟨b,ρ,0,0⟩
  have hbp := hb.1
  have hR := S.hRD.trans D.hinc
  have hcf : 0 < ip.rp.C_f := by
    rw [ip.rp.hC_f_eq]
    have := ip.rp.fc.fb.hC_a0_pos
    have := ip.rp.fc.fb.hC_z_pos
    positivity
  let q₀ := ρ/4/ip.rp.C_f
  have hq : 0 < q₀ := by unfold q₀; positivity
  obtain ⟨d₁,hd₁,hdr,hw⟩ := hred q₀ hq
  obtain ⟨d₂,hd₂,hd₂',hs⟩ := stopped_radius ip ha hb hρ hlevel hR hleft hq
  have hb' : b < ip.R_inc := by
    have h1 := Real.sqrt_le_one.mpr (hb.2.trans_le ip.rp.hb_max_one).le
    have h2 := mul_le_of_le_one_right (Real.sqrt_nonneg b) h1
    rw [Real.mul_self_sqrt hb.1.le] at h2
    linarith only [hlevel,h2,hρ,hR,hbp]
  have ha0 := S.ha
  have hW := S.hW
  obtain ⟨d₃,hd₃,hi⟩ := initial_radius ip hb hb'
    (lt_min (mul_pos ha0 (Real.sqrt_pos.mpr hbp)) (by positivity : (0:ℝ)<ρ/4))
  let r₀ := min d₂ d₃
  let δ₀ := min (d₁/2) r₀
  let e₀ := min d₂ (min S.E (ρ/4/S.W))
  have hr₀ := lt_min hd₂ hd₃
  have he₀ : 0 < e₀ := lt_min hd₂ (lt_min S.hE (by positivity))
  have hbV : b < ip.rp.fc.V_c := by linarith only [hb.2,ip.rp.hb_max_Vc,ip.rp.fc.hV_pos]
  refine ⟨r₀,hr₀,δ₀,lt_min (half_pos hd₁) hr₀,e₀,⟨he₀,(min_le_left _ _).trans_lt hd₂'⟩,?_⟩
  intro r hr δ hδ
  let B : Box := ⟨b,ρ,r,δ⟩
  let m : Family := ⟨buildChart ip.rp.fc,buildContact ip.rp B₀,stoppedChoice ip B S.R q₀⟩
  have hδd : δ < d₁ := (hδ.2.trans (min_le_left _ _)).trans_lt (half_lt_self hd₁)
  have hδr : δ ≤ r₀ := hδ.2.trans (min_le_right _ _)
  refine ⟨m,q₀,he₀,hb,hρ,hq,rfl,rfl,fun n => chartOK_buildChart ip.rp.fc n hA hbV,
    ⟨d₁,hδd,?_⟩,?_⟩
  · intro n w hav hw'
    exact ⟨(hw n w hav hw').red,
      simple_buildContact ip.rp (B := B₀) n hb hρ hA hav (hw'.trans_le hdr)⟩
  intro n x hx e he
  have hs' := stopped_spec (hs (B := B) rfl rfl (hr.2.trans (min_le_left _ _))
    (hδr.trans (min_le_left _ _)) n x hx e ⟨he.1,he.2.trans_le (min_le_left _ _)⟩)
  obtain ⟨hav,hdist,_,hu,hv,_⟩ := box_projection ha.2.1 n hx
  have hz := hw n (down p x.2) hav (hdist.trans_lt hδd)
  have hε : e < ρ/4/S.W := he.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hb,hρ,(le_div_iff₀' hcf).mp le_rfl,
    ⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩,
    ((lt_div_iff₀' hW).mp hε).le,hs',hz,htube n (z := buildContact ip.rp B₀ n (down p x.2)) hz.red
      (by linarith only [hz.lo,hbp]) hz.hi hz.small hz.path (reduced_proj_velocity hz.red),?_⟩
  have h0 := (hz.red.2.2.1 _ (left_mem_Icc.mpr hz.red.1.le))
  have hnorm := (hz.path _ (left_mem_Icc.mpr hz.red.1.le)).1
  rw [hz.red.2.1.1] at h0 hnorm
  exact hi n (hu.trans (hr.2.trans (min_le_right _ _)))
    (hv.trans (hδr.trans (min_le_right _ _))) (hnorm.trans_le D.hinc) h0

/-- Equation (2.11) with the stopped run and the data needed to continue
through the inner interval. Both levels range independently over (0,l). -/
theorem incoming_tracking (ip : IncomingParams p) (ha : admissible p) :
    small p fun B E => ∃ (m : Family) (D : LagBall ip) (S : StripData ip D B.b)
      (J : LagRates) (q : ℝ), IncomingBox ip B m E D S J q ∧ tracking p B m E := by
  obtain ⟨D,b₁,hb₁,hm₁,hj⟩ := exists_lag_scales ip ha
  obtain ⟨b₂,hb₂,_,hw⟩ := reduced_window ip D
  obtain ⟨R,hR,b₃,hb₃,_,hs⟩ := exists_strip_data ip ha D
  obtain ⟨b₄,hb₄,hf⟩ := reaction_left ha
  have hA := ip.rp.fc.hA_pos
  obtain ⟨b₅,hb₅,hsize⟩ := small_radius (f := fun t => 2*Real.sqrt t + t)
    (a := min (R/4) ip.rp.fc.A_c) (by fun_prop) (by simp [hA,hR])
  let l := min (min b₁ b₂) (min (min b₃ b₄) b₅)
  have hl : 0 < l := by dsimp only [l]; positivity
  refine ⟨l,hl,?_⟩
  intro b hb ρ hρ
  have hbp := hb.1
  have hρp := hρ.1
  have hb1 : b ∈ Ioo 0 b₁ := ⟨hbp,hb.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hb2 : b ∈ Ioo 0 b₂ := ⟨hbp,hb.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hb34 : b < min b₃ b₄ := hb.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hb3 : b ∈ Ioo 0 b₃ := ⟨hbp,hb34.trans_le (min_le_left _ _)⟩
  have hb4 : b ∈ Ioo 0 b₄ := ⟨hbp,hb34.trans_le (min_le_right _ _)⟩
  have hsize' := hsize l ⟨hl.le,(min_le_right _ _).trans (min_le_right _ _)⟩
  have hbound : 2*Real.sqrt b + ρ < min (R/4) ip.rp.fc.A_c :=
    (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb.2.le)
      (by norm_num : (0:ℝ)≤2)) hρ.2).trans hsize'
  have hmax : max ρ (2*Real.sqrt b) < ip.rp.fc.A_c := by
    have h := hbound.trans_le (min_le_right _ _)
    exact max_lt (by linarith only [h,Real.sqrt_nonneg b]) (by linarith only [h,hρp])
  have hbm := hb1.2.trans_le hm₁
  obtain ⟨hr,hc,_⟩ := roots_unique ip.rp.fc hbp
    (lt_min (hbm.trans_le ip.rp.hb_max_Vc) (hbm.trans_le ip.rp.hb_max_Ac))
  obtain ⟨J,hJ⟩ := hj b hb1
  obtain ⟨S,hS⟩ := hs b hb3
  obtain ⟨r₀,hr₀,δ₀,hδ₀,E,hE,hk⟩ := incoming_levels ip ha D ⟨hbp,hbm⟩ hρp hmax S J
    (by rw [hS]; exact hbound.trans_le (min_le_left _ _)) (hf b hb4)
    (hw (B := ⟨b,ρ,0,0⟩) hb2 hρp hmax S.c S.hc) hJ
  refine ⟨hr,hc,r₀,hr₀,δ₀,hδ₀,E,hE,?_⟩
  intro r hr δ hδ
  obtain ⟨m,q,h⟩ := hk r hr δ hδ
  exact ⟨m,D,S,J,q,h,h.tracking⟩

end FoldExit.Incoming
