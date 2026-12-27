module

public import Solution.Incoming.LayerPowers

@[expose] public section

/-! # Estimates for the actual slow source minus its reduced value -/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box}
    {S : StripData ip D B.b} {J : LagRates} {q₀ e t δ : ℝ} {n : ℕ}
    {x : Input} {z : Contact} {r : Run} {y : ℝ → X}

def stripSlope {b : ℝ} (S : StripData ip D b) :=
  |ip.rp.C_slow_L / Real.sqrt (b/4)| * S.V

def stripRemainder {b : ℝ} (S : StripData ip D b) :=
  ip.C_Ge + ip.L_G_e * S.W + stripSlope S

def memoryAmplitude (ip : IncomingParams p) (ρ : ℝ) := ip.L_G_e * (ρ/4)

lemma stripSlope_nonneg {b : ℝ} (S : StripData ip D b) : 0 ≤ stripSlope S :=
  mul_nonneg (abs_nonneg _) S.hV.le

lemma stripRemainder_pos {b : ℝ} (S : StripData ip D b) : 0 < stripRemainder S :=
  add_pos_of_pos_of_nonneg (add_pos ip.hC_Ge_pos (mul_pos
    (one_pos.trans_le ip.hL_G_e_ge) S.hW)) (stripSlope_nonneg S)

lemma Entry.layer_gap (h : Entry S J q₀ n e x z r)
    (ht : 0 < t) (hs : t ≤ r.t) (hb : e*t ≤ B.b/2)
    (s : ℝ) (hx : s ∈ Icc 0 t)
    (hl : ‖(buildChart ip.rp.fc n).lower (r.v s)‖ < ip.R_inc) :
    let g := buildChart ip.rp.fc n
    ‖slow p n g (r.v s) - slow p n g (z.path (e*s))‖ ≤ stripSlope S*e := by
  intro g
  have he := h.he.1
  obtain ⟨hu,hv⟩ := h.stopped.mild hs
  obtain ⟨hon,hh,_,hd⟩ := S.strip n h.red h.he ht hb hu hv
    (h.init.trans (min_le_left _ _)) s hx
  obtain ⟨hred,hh',hv',hq',ha',_⟩ := h.red.strip (e*s)
    ⟨mul_nonneg he.le hx.1,(mul_le_mul_of_nonneg_left hx.2 he.le).trans hb⟩
  have hv₁ : ‖r.v s‖ < ip.R_inc :=
    (h.stopped.small s ⟨hx.1,hx.2.trans hs⟩).2.trans_le (S.hRD.trans D.hinc)
  have ha₁ := lag_by_distance ip n 0 (r.v s) hv₁
  change |avg 0 - g.low (r.v s)| ≤ ‖(0:X) - g.lower (r.v s)‖ at ha₁
  rw [show avg 0 = 0 from rfl,zero_sub,abs_neg,zero_sub,norm_neg] at ha₁
  have hq₁ := (norm_Q_le _).trans_lt hv₁
  have hp := h.hb.1
  have hs' := slow_lipschitz_away ip.rp n (show 0 < B.b/4 by positivity)
    (by linarith only [h.hb.2,ip.rp.hb_max_one]) hon hred
    (hv₁.trans_le ip.hR_inc_le_V) (by linarith only [hv',ip.hR_inc_pos,ip.hR_inc_le_V])
    (hq₁.trans_le ip.hR_inc_le_Z) (by linarith only [hq'.trans_le (min_le_right _ _),
      ip.hR_inc_pos,ip.hR_inc_le_Z])
    ((ha₁.trans_lt hl).trans_le ip.hR_inc_le_A)
    (by linarith only [ha',ip.hR_inc_pos,ip.hR_inc_le_A]) hh (by linarith only [hh',hp])
  rw [stripSlope,mul_assoc]
  exact hs'.trans (mul_le_mul (le_abs_self _) hd (norm_nonneg _) (abs_nonneg _))

lemma graph_memory_norm (ip : IncomingParams p) (n : ℕ) {u v w : X}
    (hu : ‖u‖ < ip.R_inc) (hv : ‖v‖ < ip.R_inc) (hw : ‖w‖ < ip.R_inc) :
    ‖G p n 0 u w - G p n 0 v w‖ ≤ ip.L_G_e * ‖u-v‖ := by
  have hh := ip.hG_lip n 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ _ _ hu hw hv hw
  rwa [sub_self,norm_zero,max_eq_left (norm_nonneg _)] at hh

lemma Entry.layer_source (h : Entry S J q₀ n e x z r)
    (ht : 0 < t) (hs : t ≤ r.t) (hb : e*t ≤ B.b/2)
    (hl : Layer ip n (buildChart ip.rp.fc n) (center p B.b) B.b δ e t
      (proj n (down p x.1)) (proj n (down p x.2)) r.u r.v y)
    (s : ℝ) (hx : s ∈ Icc 0 t) :
    let g := buildChart ip.rp.fc n
    ‖G p n e (r.u s) (r.v s) - slow p n g (z.path (e*s))‖ ≤
      Real.exp (-Real.sqrt B.b*s) * memoryAmplitude ip B.ρ + stripRemainder S*e := by
  intro g
  obtain ⟨hu,hv,_,_,hg⟩ := hl.near _ hx
  have h₁ := ip.hG_e_lip n e hl.size _ _ hu.small hv.small
  have hh := (h.strip (t := s) ⟨hx.1,hx.2.trans hs⟩
    ((mul_le_mul_of_nonneg_left hx.2 h.he.1.le).trans hb)).2.2.1
  have h₂ := (graph_memory_norm ip n hu.small hg.small hv.small).trans
    (mul_le_mul_of_nonneg_left hh (zero_le_one.trans ip.hL_G_e_ge))
  have h₃ := h.layer_gap ht hs hb _ hx hg.small
  refine (norm_sub_le_norm_sub_add_norm_sub _ (slow p n g (r.v s)) _).trans ?_
  refine (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (G p n 0 (r.u s) (r.v s)) _).trans
    (add_le_add h₁ h₂)) h₃).trans_eq ?_
  unfold memoryAmplitude stripRemainder
  ring

end FoldExit.Incoming
