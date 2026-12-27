module

public import Solution.Incoming.JoinStrip
public import Solution.Incoming.StoppedRun

@[expose] public section

/-! # The entire incoming interval in slow time

An actual trajectory may have stopped at a first hit or at slow time
2b. Both alternatives are excluded on the incoming interval. In
particular the estimates do not presume that the hit exists.
-/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

structure Entry {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box}
    (S : StripData ip D B.b) (J : LagRates) (q₀ : ℝ) (n : ℕ) (e : ℝ) (x : Input)
    (z : Contact) (r : Run) : Prop where
  hb : B.b ∈ Ioo 0 ip.rp.b_max
  hρ : 0 < B.ρ
  hq : ip.rp.C_f*q₀ ≤ B.ρ/4
  he : e ∈ Ioo 0 S.E
  hW : S.W*e ≤ B.ρ/4
  stopped : Stopped ip B n e S.R q₀ x r
  red : ReducedWindow ip D n B.b S.c q₀ z (down p x.2)
  tube : RootTube ip D n B.b z J
  init : let g := buildChart ip.rp.fc n
    ‖proj n (down p x.1) - g.lower (proj n (down p x.2))‖ ≤ min (S.a*Real.sqrt B.b) (B.ρ/4)

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ : ℝ} {n : ℕ} {e : ℝ} {x : Input} {z : Contact} {r : Run}

lemma Entry.time (h : Entry S J q₀ n e x z r) : z.T ≤ 1 := by
  linarith only [h.red.hi,h.hb.2,ip.rp.hb_max_V,ip.rp.hV_red_le_half]

lemma Entry.strip (h : Entry S J q₀ n e x z r) {t : ℝ} (ht : t ∈ Icc 0 r.t) (ht' : e*t ≤ B.b/2) :
    let g := buildChart ip.rp.fc n
    onLower p n g (r.v t) ∧ 0 < g.height (r.v t) ∧
    ‖r.u t - g.lower (r.v t)‖ ≤ Real.exp (-Real.sqrt B.b*t) * (B.ρ/4) + S.W*e ∧
    ‖r.v t - z.path (e*t)‖ ≤ S.V*e := by
  intro g
  let T := min r.t (B.b/2/e)
  have hT : 0 < T := lt_min h.stopped.pos (div_pos (half_pos h.hb.1) h.he.1)
  have htT : t ≤ T := le_min ht.2 ((le_div_iff₀' h.he.1).mpr ht')
  obtain ⟨hu,hv⟩ := h.stopped.mild (show T ≤ r.t from min_le_left _ _)
  obtain ⟨hon,hh,hfast,hslow⟩ := S.strip n h.red h.he hT
    ((le_div_iff₀' h.he.1).mp (min_le_right _ _)) hu hv
    (h.init.trans (min_le_left _ _)) t ⟨ht.1,htT⟩
  exact ⟨hon,(div_pos h.hb.1 (by norm_num : (0:ℝ)<4)).trans_le hh,
    hfast.trans (add_le_add (mul_le_mul_of_nonneg_left
      (h.init.trans (min_le_right _ _)) (Real.exp_pos _).le) le_rfl),hslow⟩

lemma Entry.join (h : Entry S J q₀ n e x z r) {t : ℝ} (ht : t ≤ r.t) (ht' : B.b/4 ≤ e*t) :
    LagRun ip D n B.b e (B.b/4/e) t S.I S.Y z r.u r.v := by
  obtain ⟨hu,hv⟩ := h.stopped.mild ht
  exact S.join n h.red h.he (mul_div_cancel₀ _ h.he.1.ne') ((div_le_iff₀' h.he.1).mpr ht')
    ((mul_le_mul_of_nonneg_left ht h.he.1.le).trans h.stopped.time) hu hv
    (fun s hs => h.stopped.small s ⟨hs.1,hs.2.trans ht⟩) (h.init.trans (min_le_left _ _))

lemma Entry.low (h : Entry S J q₀ n e x z r) {t : ℝ} (ht : t ∈ Icc 0 r.t)
    (hon : onLower p n (buildChart ip.rp.fc n) (r.v t)) :
    (buildChart ip.rp.fc n).low (r.v t) ≤ B.ρ/4 := by
  have hf := chart_fold_norm_le ip.rp.fc n hon.1.2.2
  rw [← ip.rp.hC_f_eq] at hf
  have hp : 0 ≤ ip.rp.C_f := by
    rw [ip.rp.hC_f_eq]
    have := ip.rp.fc.fb.hC_a0_pos
    have := ip.rp.fc.fb.hC_z_pos
    positivity
  exact hon.2.2.2.1.trans ((le_abs_self _).trans (hf.trans
    ((mul_le_mul_of_nonneg_left (h.stopped.fluct t ht).2.le hp).trans h.hq)))

lemma Entry.separation (h : Entry S J q₀ n e x z r)
    (C : LagConstants ip D J S.I S.Y) {M : ℝ}
    (hM : max C.M (4*C.K/B.ρ) ≤ M) :
    z.T - M * η e ^ 2 < e*r.t := by
  by_contra! hT
  have hM1 := C.hM.trans ((le_max_left _ _).trans hM)
  have hr : M * η e ^ 2 ≤ z.T-e*r.t := by linarith only [hT]
  obtain ⟨hpos,hscale⟩ := overlap_scale h.he.1 hM1 hr
  have ht := right_mem_Icc.mpr h.stopped.pos.le
  have ht' := h.stopped.pos
  have hh : avg (r.u r.t) = B.ρ :=
    h.stopped.term.resolve_right (by linarith only [hpos,h.red.hi])
  have hρ := h.hρ
  let g := buildChart ip.rp.fc n
  by_cases hshort : e*r.t ≤ B.b/2
  · obtain ⟨hon,_,hfast,_⟩ := h.strip ht hshort
    have h0 := lag_by_distance ip n (r.u r.t) (r.v r.t)
      ((h.stopped.small _ ht).2.trans_le (S.hRD.trans D.hinc))
    have he1 : Real.exp (-Real.sqrt B.b*r.t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.sqrt_nonneg _)) ht'.le)
    have hu := ((abs_le.mp h0).2.trans hfast)
    linarith only [hu,h.low ht hon,mul_le_of_le_one_left (by positivity : 0 ≤ B.ρ/4) he1,h.hW,hh,hρ]
  have hj := h.join le_rfl (by linarith only [hshort,h.hb.1])
  have hM' := (le_max_left _ _).trans hM
  have htr := hj.tracking C h.tube ((mul_le_mul_of_nonneg_right hM' (sq_nonneg _)).trans hr)
    r.t (right_mem_Icc.mpr hj.hst)
  obtain ⟨_,_,hlag,_,hon,_⟩ := htr
  have h1 : z.T-e*r.t ≤ 1 := (sub_le_self _ (mul_nonneg h.he.1.le ht'.le)).trans h.time
  have h2 := hscale.trans (mul_le_of_le_one_right hpos.le (Real.sqrt_le_one.mpr h1))
  have h3 := (div_le_iff₀ hρ).mp ((le_max_right _ _).trans hM)
  have h4 : C.K*e/(z.T-e*r.t) ≤ B.ρ/4 := by
    rw [div_le_iff₀ hpos]
    linarith only [mul_le_mul_of_nonneg_right h3 h.he.1.le,mul_le_mul_of_nonneg_right h2 hρ.le]
  have h5 := (abs_lt.mp (hlag.trans_le h4)).2
  unfold lag at h5
  linarith only [hh,h5,h.low ht hon,hρ]

def trackBound {b : ℝ} (S : StripData ip D b) (C : LagConstants ip D J S.I S.Y) (ρ : ℝ) :=
  max (max (ρ/4) S.W) (max S.V (max C.W C.P))

lemma trackBound_pos {b : ℝ} (S : StripData ip D b) (C : LagConstants ip D J S.I S.Y) (ρ : ℝ) :
    0 < trackBound S C ρ := S.hW.trans_le ((le_max_right _ _).trans (le_max_left _ _))

private lemma slow_error_bound {A K d : ℝ} (he : 0 < e) (hA : 0 ≤ A) (hK : A ≤ K) :
    A*e ≤ K*e*(1+|Real.log d|) :=
  (mul_le_mul_of_nonneg_right hK he.le).trans (le_mul_of_one_le_right
    (mul_nonneg (hA.trans hK) he.le) (le_add_of_nonneg_right (abs_nonneg _)))

private lemma strip_error_bound {A W K d E : ℝ} (he : 0 < e) (hd : d ∈ Ioc (0:ℝ) 1)
    (hE : 0 ≤ E) (hW : 0 ≤ W) (hA : A ≤ K) (hK : W ≤ K) :
    E*A + W*e ≤ K*(E + e/d) := by
  rw [mul_add K,mul_comm E]
  exact add_le_add (mul_le_mul_of_nonneg_right hA hE) (mul_le_mul hK
    (le_div_iff₀ hd.1 |>.mpr (mul_le_of_le_one_right he.le hd.2)) he.le (hW.trans hK))

theorem Entry.tracking (h : Entry S J q₀ n e x z r)
    (C : LagConstants ip D J S.I S.Y) {M : ℝ}
    (hM : max C.M (4*C.K/B.ρ) ≤ M) {θ : ℝ} (hθ : θ ∈ Icc 0 (z.T - M*η e^2)) :
    let K := trackBound S C B.ρ
    let t := θ/e
    let d := z.T-θ
    let g := buildChart ip.rp.fc n
    t ≤ r.t ∧ onLower p n g (r.v t) ∧ 0 < g.height (r.v t) ∧
      ‖r.u t - g.lower (r.v t)‖ ≤ K*(Real.exp (-Real.sqrt B.b*t) + e/d) ∧
      ‖r.v t - z.path θ‖ ≤ K*e*(1+|Real.log d|) := by
  intro K t d g
  have he := h.he.1
  have hM' := (le_max_left _ _).trans hM
  have het : e*t = θ := mul_div_cancel₀ _ he.ne'
  have ht : t ∈ Icc 0 r.t :=
    ⟨div_nonneg hθ.1 he.le,(div_le_iff₀' he).mpr (hθ.2.trans (h.separation C hM).le)⟩
  have hr : C.M * η e ^ 2 ≤ d :=
    (mul_le_mul_of_nonneg_right hM' (sq_nonneg _)).trans (by unfold d; linarith only [hθ.2])
  have hd : d ∈ Ioc (0:ℝ) 1 :=
    ⟨(overlap_scale he C.hM hr).1,(sub_le_self _ hθ.1).trans h.time⟩
  have hK : 0 < K := trackBound_pos S C B.ρ
  have hK₁ : max (B.ρ/4) S.W ≤ K := le_max_left _ _
  have hK₂ : max S.V (max C.W C.P) ≤ K := le_max_right _ _
  refine ⟨ht.2,?_⟩
  by_cases hsmall : e*t ≤ B.b/2
  · obtain ⟨hon,hh,hfast,hslow⟩ := h.strip ht hsmall
    rw [het] at hslow
    exact ⟨hon,hh,hfast.trans (strip_error_bound he hd (Real.exp_pos _).le S.hW.le
      ((le_max_left _ _).trans hK₁) ((le_max_right _ _).trans hK₁)),
      hslow.trans (slow_error_bound he S.hV.le ((le_max_left _ _).trans hK₂))⟩
  have hj := h.join ht.2 (by linarith only [hsmall,h.hb.1])
  obtain ⟨_,hslow,_,hfast,hon,hh,_⟩ :=
    hj.tracking C h.tube (by rw [het]; exact hr) t (right_mem_Icc.mpr hj.hst)
  rw [het] at hslow hfast
  have hKW : max C.W C.P ≤ K := (le_max_right _ _).trans hK₂
  refine ⟨hon,hh,hfast.trans ?_,hslow.trans ?_⟩
  · rw [mul_div_assoc]
    exact mul_le_mul ((le_max_left _ _).trans hKW)
      (le_add_of_nonneg_left (Real.exp_pos _).le) (div_nonneg he.le hd.1.le) hK.le
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hKW) he.le)
      (add_nonneg zero_le_one (abs_nonneg _))

theorem Entry.leading (h : Entry S J q₀ n e x z r)
    (C : LagConstants ip D J S.I S.Y) {M : ℝ}
    (hM : max C.M (4*C.K/B.ρ) ≤ M) {t : ℝ} (ht : e*t ∈ Icc (B.b/4) (z.T - M*η e^2)) :
    let g := buildChart ip.rp.fc n
    let K := S.I + 1/(B.b/2) + (C.remainder + 1)/J.c
    let d := z.T-e*t
    |lag g r.u r.v t + e / (4 * κ p n g z * d)| ≤
      K * (e / Real.sqrt d + e^2 / d ^ (5/2 : ℝ)) := by
  have htr : t ≤ r.t := (mul_le_mul_iff_right₀ h.he.1).mp (ht.2.trans (h.separation C hM).le)
  have hj := h.join htr ht.1
  have hM' := (le_max_left _ _).trans hM
  exact hj.leading C h.tube
    ((mul_le_mul_of_nonneg_right hM' (sq_nonneg _)).trans (by linarith only [ht.2]))
    (half_pos h.hb.1) (by rw [mul_div_cancel₀ _ h.he.1.ne']; linarith only [h.red.lo])

end FoldExit.Incoming
