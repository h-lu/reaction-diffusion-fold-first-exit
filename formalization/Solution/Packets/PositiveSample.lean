module

public import Solution.Packets.PulseBackground

public section

/-! # A fixed positive parameter limit samples the initial flat datum -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Packets
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}
open FoldExit.SmoothInput
variable {D₁ : Box} {τ : ℕ → ℝ}
open FoldExit.Homogeneous FoldExit.Dual
variable {A D L : ℝ} {f f' : ℝ → X} {ι : Type} {l₀ : Filter ι}
open MeasureTheory
variable {G : Chart} {V : ℕ → ℝ → X} {F : ℝ → X}

lemma cut_time (J : Upper.Context h) (ht : T ∈ Ioc 0 J.box.layer.scale.d)
    (hx : x ∈ ball p B) (he : ε ∈ Ioo 0 E) : T/ε ≤ (m.run 0 ε x).t := by
  apply (J.box.layer.window.entry 0 x hx ε he).layer_time J.box.layer.scale
    (he.2.trans_le J.box.layer.cutoff)
  rw [mul_div_cancel₀ _ he.1.ne']
  exact ht.2

lemma background_control (J : Upper.Context h) (ht : T ∈ Ioc 0 J.box.layer.scale.d)
    (hx : x ∈ ball p B) (hn : 0 < n) (he : ε ∈ Ioo 0 E) :
    ContinuousOn (background p m x T n ε) (Ici 0) ∧
      ∀ s ≥ 0, ‖background p m x T n ε s‖ ≤ ip.R_inc := by
  have hm := ((h.H.entry 0 _ hx _ he).stopped.mild (cut_time J ht hx he)).1
  have hi (s : ℝ) (hs : 0 ≤ s) : min (clock p n ε s) (T/ε) ∈ Icc 0 (T/ε) :=
    ⟨le_min (div_nonneg hs (mul_pos he.1 (mu_pos ip.rp.fc.fb.hL hn)).le)
      (div_pos ht.1 he.1).le,min_le_right _ _⟩
  refine ⟨hm.2.1.comp (f:=fun s => min (clock p n ε s) (T/ε))
    (by unfold clock; fun_prop) (fun s hs => hi s hs),?_⟩
  intro s hs
  have A := J.box.layer.window.entry 0 x hx ε he
  have hb := A.layer_window J.box.layer.scale
    (A.layer_input J.box.layer.scale h.hh hx J.box.layer.fast J.box.layer.slow)
    (he.2.trans_le J.box.layer.cutoff) (div_pos ht.1 he.1)
    (by rw [mul_div_cancel₀ _ he.1.ne']; exact ht.2) _ (hi s hs)
  exact hb.1.le.trans (half_le_self ip.hR_inc_pos.le)

lemma initial_motion (h : Setup ip B m E b θ I) (hx : (flat a,v) ∈ ball p B) (hs : smooth p v) :
    ∃ C > (0:ℝ), ∀ ε ∈ Ioo 0 E, let r := m.run 0 ε (flat a,v)
      ∀ t ∈ Icc 0 r.t, ‖r.u t - flat a‖ ≤ t*C := by
  obtain ⟨C,hc,hC⟩ := smooth_trajectories h hx (regular_pair h.hh hs a) 0
  refine ⟨C,hc,?_⟩
  intro ε he r t ht
  have hm := ((h.H.entry 0 _ hx _ he).stopped.mild ht.2).1
  have heq := (hm.2.2 t (right_mem_Icc.mpr ht.1)).2.2
  simp only [proj_zero,down_flat h.hh,sub_zero,one_mul,heat_flat p ht.1] at heq
  dsimp only [r]
  rw [heq,add_sub_cancel_left]
  apply le_trans _ (le_of_eq (show (∫ _ in (0:ℝ)..t, C) = t*C by
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]))
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ ?_) intervalIntegrable_const
  intro s hs
  exact (norm_heat_le p (sub_nonneg.mpr hs.2) _).trans
    (hC 0 ε he s ⟨hs.1.le,hs.2.trans ht.2⟩).sources.fast.norm

lemma positive_limit (J : Upper.Context h) (hx : (flat a,v) ∈ ball p B) (hs : smooth p v)
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝 t)) (hp : 0 < t)
    (hi : ∀ᶠ i in atTop, e i ∈ Ioo 0 E) (ht : T ∈ Ioc 0 J.box.layer.scale.d) (hs' : 0 < s) :
    Tendsto (fun i => background p m (flat a,v) T (N i) (e i) s) atTop (𝓝 (flat a)) := by
  have hl := ip.rp.fc.fb.hL
  have he' := hi.mono fun _ h => h.1
  have h₁ : Tendsto (fun i => clock p (N i) (e i) s) atTop (𝓝 0) := by
    have h₂ := (clock_scale hl hn he' s).div he hp.ne'
    rw [zero_div] at h₂
    refine h₂.congr' ?_
    filter_upwards [he'] with i hi'
    rw [Pi.div_apply,mul_div_cancel_left₀ _ hi'.ne']
  obtain ⟨C,_,hC⟩ := initial_motion h hx hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun i => clock p (N i) (e i) s * C) atTop (𝓝 0) by simpa using h₁.mul_const C)
  filter_upwards [hi,clock_pos hl hn he' hs',before_cut hl hn he' ht.1 s] with i hi' h₃ h₄
  rw [background,min_eq_left h₄]
  exact hC _ hi' _ ⟨h₃.le,h₄.trans (cut_time J ht hx hi')⟩

end FoldExit.Packets
