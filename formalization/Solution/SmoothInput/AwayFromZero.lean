module

public import Solution.SmoothInput.CoarseWindow

public section

/-! # A modulus of exit continuity on a positive interval -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothInput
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
variable {U : Set X} {F : ℕ → X → ℝ → Exit}
variable {A : Airy} {D : ℕ → Input → Exit} {Y : ℝ} {r₁ r₂ : Run}

lemma amplifies (ip : IncomingParams p) (hb : 0 < b) (hs : 0 < s) (ht : s ≤ t)
    (ht' : t ≤ 1) :
    Accuracy.amplification ip b t ≤
      Real.exp (Accuracy.lipschitz ip 1 * (2*b/s)) := by
  have hp := hs.trans_le ht
  apply Real.exp_le_exp.mpr
  apply mul_le_mul _ (div_le_div_of_nonneg_left (by positivity) hs ht) (by positivity)
    (Accuracy.lip_pos ip 1).le
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_right ht' (zero_le_one.trans ip.hL_G_e_ge))

lemma away (J : Upper.Context h) (q : Interval h E') (hx : x ∈ ball p B)
    (hs : 0 < s) (hd : 0 < δ) :
    ∀ᶠ y in 𝓝 x, y ∈ ball p B → ∀ t ∈ Ioo 0 E', s ≤ t → ∀ n,
      dist (actual n m t y) (actual n m t x) ≤ δ := by
  obtain ⟨Y,hy,hc⟩ := q.control
  let K := Real.exp (Accuracy.lipschitz ip 1 * (2*B.b/s))
  have ht : Tendsto (fun y => K*‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using ((continuous_id.sub (continuous_const (y:=x))).norm.const_mul K).tendsto x
  have hv := ht.add ((ht.div_const (rise B.ρ)).const_mul (1+Y))
  rw [zero_div,mul_zero,zero_add] at hv
  filter_upwards [ht.eventually (gt_mem_nhds (rise_pos h.H.hρ)),hv.eventually_le_const hd]
    with y hy' he' hu t he hl n
  exact (coarse_gap J (q.param he) hy (hc t he) hu hx
    (mul_le_mul_of_nonneg_right (amplifies ip h.H.hb.1 hs hl
      ((q.param he).2.trans J.unit).le) (norm_nonneg _)) hy' n).trans he'

lemma near_base (q : Interval h E') (hd : 0 < δ) :
    ∃ s ∈ Ioo 0 E', ∀ t ∈ Ioo 0 E', t ≤ s → ∀ n, ∀ x ∈ ball p B,
      dist (actual n m t x) (actual n m s x) ≤ δ := by
  obtain ⟨D,hD⟩ := q.series
  obtain ⟨r,hr,hr'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' q.range.1).mp
    (uniform_base hD q.range.1 (half_pos hd))
  let s := min E' r/2
  have hs : s ∈ Ioo 0 (min E' r) :=
    ⟨half_pos (lt_min q.range.1 hr),half_lt_self (lt_min q.range.1 hr)⟩
  have hh := (lt_min_iff.mp hs.2)
  refine ⟨s,⟨hs.1,hh.1⟩,fun t ht hts n x hx => ?_⟩
  let y := base n B m (down p x.2)
  have hu : ∀ ε ∈ Ioo 0 r, dist (actual n m ε x) y ≤ δ/2 := by
    intro ε he
    rw [dist_eq_norm]
    exact (Estimate.norm_le _).trans (hr' he n _ hx)
  exact (_root_.dist_triangle _ y _).trans ((add_le_add (hu t ⟨ht.1,hts.trans_lt hh.2⟩)
    ((dist_comm _ _).trans_le (hu s ⟨hs.1,hh.2⟩))).trans_eq (add_halves δ))

theorem uniform_input (J : Upper.Context h) (q : Interval h E') (hx : x ∈ ball p B)
    (hd : 0 < δ) :
    ∀ᶠ y in 𝓝 x, y ∈ ball p B → ∀ n, close E' (fun t => actual n m t y)
      (fun t => actual n m t x) δ := by
  have hd' : 0 < δ/3 := by positivity
  obtain ⟨s,hs,hb⟩ := near_base q hd'
  filter_upwards [away J q hx hs.1 hd'] with y hy hu n t ht
  rcases le_total s t with hl|hl
  · exact (hy hu t ht hl n).trans (by linarith)
  have he := _root_.dist_triangle (actual n m t y) (actual n m s y) (actual n m s x)
  have he' := _root_.dist_triangle (actual n m t y) (actual n m s x) (actual n m t x)
  exact he'.trans ((add_le_add (he.trans (add_le_add (hb t ht hl n y hu) (hy hu s hs le_rfl n)))
    ((dist_comm _ _).trans_le (hb t ht hl n x hx))).trans_eq (by ring))

end FoldExit.SmoothInput
