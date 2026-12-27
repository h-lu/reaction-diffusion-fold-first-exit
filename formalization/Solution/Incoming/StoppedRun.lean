module

public import Solution.Incoming.SafeWindow

@[expose] public section

/-! # Trajectories stopped at the section or at slow time 2b -/

noncomputable section
open Set Filter Topology
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.Geometry FoldExit.PDE

structure Stopped {p : Model} (ip : IncomingParams p) (B : Box) (n : ℕ)
    (e R q₀ : ℝ) (x : Input) (r : Run) : Prop where
  pos : 0 < r.t
  time : e*r.t ≤ 2*B.b
  prior : ∀ t ∈ Ico 0 r.t, avg (r.u t) < B.ρ
  term : avg (r.u r.t) = B.ρ ∨ e*r.t = 2*B.b
  extend : ∃ T > r.t, (∀ t ∈ Icc 0 T, safe p e (r.u t) (r.v t)) ∧
    mild p n 1 0 (Icc 0 T) (proj n (down p x.1)) (fun t => F p n e (r.u t) (r.v t)) r.u ∧
    mild p n e 0 (Icc 0 T) (proj n (down p x.2)) (fun t => e • G p n e (r.u t) (r.v t)) r.v
  half : ∀ t ∈ Icc 0 r.t, ‖r.u t‖ < R/2 ∧ ‖r.v t‖ < R/2
  fluct : ∀ t ∈ Icc 0 r.t, ‖Q (r.u t)‖ < q₀ ∧ ‖Q (r.v t)‖ < q₀

variable {p : Model} {ip : IncomingParams p} {B : Box} {n : ℕ} {e R q₀ : ℝ} {x : Input} {r : Run}

lemma Stopped.small (h : Stopped ip B n e R q₀ x r) (t : ℝ) (ht : t ∈ Icc 0 r.t) :
    ‖r.u t‖ < R ∧ ‖r.v t‖ < R := by
  have hR : R/2 < R := by linarith only [(h.half t ht).1,norm_nonneg (r.u t)]
  exact ⟨(h.half t ht).1.trans hR,(h.half t ht).2.trans hR⟩

lemma Stopped.first (h : Stopped ip B n e R q₀ x r) (hit : avg (r.u r.t) = B.ρ) :
    FoldExit.first p B n e x r := ⟨h.pos,hit,h.prior,h.extend⟩

lemma Stopped.mild (h : Stopped ip B n e R q₀ x r) {t : ℝ} (ht : t ≤ r.t) :
    FoldExit.mild p n 1 0 (Icc 0 t) (proj n (down p x.1)) (fun s => F p n e (r.u s) (r.v s)) r.u ∧
    FoldExit.mild p n e 0 (Icc 0 t) (proj n (down p x.2)) (fun s => e • G p n e (r.u s) (r.v s)) r.v := by
  obtain ⟨T,hT,_,hu,hv⟩ := h.extend
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right (ht.trans hT.le)
  exact ⟨mild_mono hu hsub,mild_mono hv hsub⟩

lemma bounds_closed {u : ℝ → X} {T a b : ℝ} (hT : 0 < T) (hu : ContinuousOn u (Icc 0 T))
    (h : ∀ t ∈ Ico 0 T, avg (u t) ∈ Ioo a b) : ∀ t ∈ Icc 0 T, avg (u t) ∈ Icc a b := by
  intro t ht
  rcases ht.2.eq_or_lt with rfl|hlt
  · have hm : Icc 0 t ∈ 𝓝[<] t :=
      mem_of_superset (Ioo_mem_nhdsLT hT) Ioo_subset_Icc_self
    have htend : Tendsto (fun s => avgCLM (u s)) (𝓝[<] t) (𝓝 (avg (u t))) :=
      avgCLM.continuous.continuousAt.tendsto.comp
        ((hu t ht).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hm)))
    refine isClosed_Icc.mem_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with s hs
    exact Ioo_subset_Icc_self (h s ⟨hs.1.le,hs.2⟩)
  exact Ioo_subset_Icc_self (h t ⟨ht.1,hlt⟩)

lemma small_stopped {u v : ℝ → X} {b ρ T : ℝ}
    (hb : b ∈ Ioo (0:ℝ) 1) (hρ : 0 < ρ) (he : 0 < e)
    (hlevel : 2*Real.sqrt b + ρ < R/4) (hT : e*T ≤ 2*b)
    (h1 : ∀ t ∈ Icc 0 T, avg (u t) ∈ Icc (-(2*Real.sqrt b)) ρ)
    (h2 : ∀ t ∈ Icc 0 T, avg (v t) = b-e*t)
    (h3 : ∀ t ∈ Icc 0 T, ‖Q (u t)‖ < R/4 ∧ ‖Q (v t)‖ < R/4) :
    ∀ t ∈ Icc 0 T, ‖u t‖ < R/2 ∧ ‖v t‖ < R/2 := by
  intro t ht
  have hu : |avg (u t)| ≤ 2*Real.sqrt b + ρ := by
    obtain ⟨hlo,hhi⟩ := h1 t ht
    rw [abs_le]
    constructor <;> linarith only [hlo,hhi,hρ,Real.sqrt_nonneg b]
  have hv : |avg (v t)| ≤ b := by
    rw [h2 t ht,abs_le]
    constructor <;> linarith only [hT,mul_nonneg he.le ht.1,mul_le_mul_of_nonneg_left ht.2 he.le]
  have hb' : b ≤ Real.sqrt b := by
    simpa only [Real.mul_self_sqrt hb.1.le] using
      mul_le_of_le_one_right (Real.sqrt_nonneg b) (Real.sqrt_le_one.mpr hb.2.le)
  obtain ⟨hqu,hqv⟩ := h3 t ht
  exact ⟨(norm_mean_fluct _).trans_lt (by linarith only [hqu,hu,hlevel,hρ,Real.sqrt_nonneg b]),
    (norm_mean_fluct _).trans_lt (by linarith only [hqv,hv,hb',hlevel,hρ,Real.sqrt_nonneg b])⟩

/-- All choices of the fast radius, the slow radius and the parameter
cutoff below d work simultaneously for every rank. -/
theorem stopped_radius (ip : IncomingParams p) (ha : admissible p)
    {b ρ : ℝ} (hb : b ∈ Ioo 0 ip.rp.b_max) (hρ : 0 < ρ)
    (hlevel : 2*Real.sqrt b + ρ < R/4) (hR : R ≤ ip.R_inc)
    (hleft : ∀ y ∈ Icc (-b) b, 2*b ≤ p.f (-(2*Real.sqrt b),y,0))
    (hq : 0 < q₀) :
    ∃ d > (0:ℝ), d < 1 ∧ ∀ {B : Box}, B.b = b → B.ρ = ρ → B.r ≤ d → B.δ ≤ d →
      ∀ n : ℕ, ∀ x ∈ ball p B, ∀ e ∈ Ioo 0 d, ∃ r, Stopped ip B n e R q₀ x r := by
  have hR0 : 0 < R := by linarith only [hlevel,hρ,Real.sqrt_nonneg b]
  have hR4 : R/4 ≤ ip.R_inc/4 := by linarith only [hR]
  have hF := ip.hL_F_e_ge
  have hc := ip.hC_Fe_pos
  have hp := hb.1
  have hsafe := ip.he_safe_pos
  let a := min (min (R/4) (b/(4*ip.L_F_e))) q₀
  have ha0 : 0 < a := by unfold a; positivity
  obtain ⟨d₁,hd₁,hfl⟩ := small_fluct_radius ip ha0
  have hca := (roots_unique ip.rp.fc hb.1
    (lt_min (hb.2.trans_le ip.rp.hb_max_Vc) (hb.2.trans_le ip.rp.hb_max_Ac))).2.1
  have hc1 := sub_pos.mpr hca.1
  have hc2 : 0 < ρ - center p b := by linarith only [hca.2,hρ,Real.sqrt_nonneg b]
  let d₂ := min ((center p b - -(2*Real.sqrt b))/2) ((ρ-center p b)/2)
  have hd₂ : 0 < d₂ := lt_min (half_pos hc1) (half_pos hc2)
  let d := min (min d₁ d₂) (min (1/2) (min ip.e_safe (b/4/ip.C_Fe)))
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨d,hd,hd',?_⟩
  rintro ⟨b',ρ',r,δ⟩ hb' hρ' hr hδ n x hx e he
  change b' = b at hb'
  change ρ' = ρ at hρ'
  subst b ρ
  let u₀ := proj n (down p x.1)
  let v₀ := proj n (down p x.2)
  obtain ⟨_,_,hav,hu,_,hqu,hqv⟩ := box_projection ha.2.1 n hx
  have he' : e ∈ Ioo 0 ip.e_safe :=
    ⟨he.1,he.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hFe := (lt_div_iff₀' hc).mp (show e < b'/4/ip.C_Fe from
    he.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hU : |avg u₀ - center p b'| ≤ d₂ := by
    have hv : |avg u₀ - avg (flat (center p b'))| ≤ ‖u₀ - flat (center p b')‖ :=
      lp.norm_apply_le_norm (by simp) (u₀ - flat (center p b')) 0
    rw [Spectral.avg_flat] at hv
    exact hv.trans (hu.trans (hr.trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hUa : avg u₀ ∈ Ioo (-(2*Real.sqrt b')) ρ' := by
    refine ⟨?_,?_⟩
    · have h : d₂ ≤ (center p b' - -(2*Real.sqrt b'))/2 := min_le_left _ _
      linarith only [(abs_le.mp hU).1,h,hca.1]
    · have h : d₂ ≤ (ρ'-center p b')/2 := min_le_right _ _
      linarith only [(abs_le.mp hU).2,h,hc2]
  have hd1 : d ≤ d₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hf := hfl (u := u₀) (v := v₀) ⟨he.1.le,(he.2.trans hd').le⟩
    (hqu.trans (hr.trans hd1)) (hqv.trans (hδ.trans hd1))
  have haa : a ≤ min (ip.R_inc/4) (b'/(4*ip.L_F_e)) :=
    (min_le_left _ _).trans (min_le_min hR4 le_rfl)
  obtain ⟨T,hT,T',hT',u,v,hu',hv',hbd,hdomain,hend⟩ := exists_coupled_run_until ip n
    hb.1 hρ hb.2 he' (hlevel.trans_le hR4) hleft hFe (proj_idem _ _) (proj_idem _ _)
    hav hUa ⟨hf.1.trans_le haa,hf.2.trans_le haa⟩
  have ht : e*T ≤ 2*b' := (le_div_iff₀' he.1).mp hT.2
  have hsub : Icc 0 T ⊆ Icc 0 T' := Icc_subset_Icc_right hT'.le
  have huv := mild_mono hu' hsub
  have hvv := mild_mono hv' hsub
  have hq' := safe_fluctuation ip n ⟨he.1.le,he'.2.le⟩ hT.1.le
    (ht.trans (by linarith only [hb.2])) huv hvv
    (fun t ht => ⟨(hbd t (hsub ht)).1,(hbd t (hsub ht)).2.1⟩)
  have hsmall : ∀ t ∈ Icc 0 T, ‖Q (u t)‖ < a ∧ ‖Q (v t)‖ < a :=
    fun t ht => ⟨(hq' t ht).1.trans_lt hf.1,(hq' t ht).2.trans_lt hf.2⟩
  have hR' : a ≤ R/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hq'' : a ≤ q₀ := min_le_right _ _
  refine ⟨⟨u,v,T⟩,hT.1,ht,fun t h => (hdomain t h).2,hend.imp_right And.left,
    ⟨T',hT',fun t h => (hbd t h).2.2,hu',hv'⟩,?_,
    fun t h => ⟨(hsmall t h).1.trans_le hq'',(hsmall t h).2.trans_le hq''⟩⟩
  refine small_stopped ⟨hb.1,hb.2.trans_le ip.rp.hb_max_one⟩ hρ he.1 hlevel ht
    (bounds_closed hT.1 huv.2.1 hdomain) ?_
    (fun t h => ⟨(hsmall t h).1.trans_le hR',(hsmall t h).2.trans_le hR'⟩)
  intro t ht'
  rw [avg_v_eq he.1.le hvv ht',hav]

end FoldExit.Incoming
