module

public import Solution.Density.InvisibleSources

public section

/-! # A uniform short interval for bounded families of high regularity -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FoldExit.Density

set_option autoImplicit false
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry FoldExit.Incoming
open FoldExit.Observation FoldExit.Estimate FoldExit.Regularity FoldExit.Smoothing
open FoldExit.ReducedError FoldExit.Tails FoldExit.LocalFlow FoldExit.Leakage FoldExit.Sensitivity FoldExit.Kernel
open FoldExit.Coupling FoldExit.Background FoldExit.Principal FoldExit.Detection

variable {p : Model} {B D : Box} {m : Family} {x y : Input} {k n j d i : ℕ}
  {a t s c C K E b θ ε L A M T γ σ δ τ α : ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
  {W : Sensitivity.Domain ip B m} {hl : 0 < p.L}
  {u v w z : X} {ys : ℕ → Input} {ts ss : ℕ → ℝ}
  {φ ψ : Reaction} {lam : Option ℝ} {fast : Bool} {Z Y : X →L[ℝ] X}


open FoldExit.Dual FoldExit.Stationary
variable {G : ℝ → X →L[ℝ] X} {U V f g : ℝ → X}
  {P : Evolution p T K G} {H : Correction.Patch h}


lemma small_from_tail (hl : 0 < p.L) (k : ℕ) (A : ℝ) (hδ : 0 < δ) :
    ∃ a > (0:ℝ), ∀ {u : X} {c : ℝ}, Sob p (k+2) u A → ‖u-flat c‖ ≤ a →
      Sob p k (u-flat c) δ := by
  have hq : Tendsto (q p) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) (Curvature.frequency_limit hl)
  obtain ⟨n,hn,hb⟩ := ((eventually_gt_atTop 0).and
    ((hq.const_div_atTop A).eventually_le_const (half_pos hδ))).exists
  let D := Real.sqrt (q p n ^ k)
  have hd : 0 < D := Real.sqrt_pos.mpr (pow_pos (q_pos p n) _)
  refine ⟨δ/2/D,by positivity,?_⟩
  intro u c hu hc
  have hh := gain_tail (k:=k) (l:=1) hu n
  rw [pow_one] at hh
  exact (local_sob hn hc hh).mono ((add_le_add (mul_div_cancel₀ _ hd.ne').le hb).trans_eq (add_halves δ))

lemma short_fields (J : Upper.Context h) (k : ℕ) (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ a > (0:ℝ), a ≤ B.b/4 ∧ ∀ {x}, x ∈ ball p B → tiny p B.b a x →
      Smoothing.atInput p (k+2) x A →
      ∀ t ∈ Ioc 0 a, let v := (contact p 0 m x).path t
        nearCenter p B.b k ((graph ip).lower v) v δ := by
  obtain ⟨C,_,hb⟩ := initial_order (S:=h.S) (J:=h.J) (q₀:=h.q₀) h.W.region hA (k+2)
  obtain ⟨c,hc,hs⟩ := small_from_tail ip.rp.fc.fb.hL k C hδ
  obtain ⟨a,ha,hb',hw⟩ := LocalFlow.common_time h.H h.hh h.smooth J.inside hc
  refine ⟨a,ha,hb',?_⟩
  intro x hx hy hin t ht v
  have ht' : t ∈ Ico 0 (contact p 0 m x).T :=
    ⟨ht.1.le,by linarith only [h.H.hb.1,(input_red h.H 0 hx).lo,hb',ht.2]⟩
  obtain ⟨_,hv,hu⟩ := interior_live h.H hx ht'
  have hh : ∀ᶠ e in 𝓝[>] (0:ℝ),
      nearCenter p B.b k ((m.run 0 e x).u (t/e)) ((m.run 0 e x).v (t/e)) δ := by
    filter_upwards [Ioo_mem_nhdsGT h.H.hE,Ioo_mem_nhdsGT ha] with e he he'
    have hte := div_nonneg ht.1.le he.1.le
    obtain ⟨hle,hb₀⟩ := hw 0 x hx hy e he he'.2 (t/e) hte
      (by rw [mul_div_cancel₀ _ he.1.ne']; exact ht.2)
    have hh := hb (h.H.entry 0 x hx e he) (he.2.le.trans h.heR) hin _ ⟨hte,hle⟩
    exact ⟨hs hh.fast hb₀.fast.norm,hs hh.slow hb₀.slow.norm⟩
  exact ⟨sob_limit ((hu ht.1).sub_const _) tendsto_const_nhds (hh.mono fun _ hi => hi.fast),
    sob_limit (hv.sub_const _) tendsto_const_nhds (hh.mono fun _ hi => hi.slow)⟩

lemma early_of_pos (hG : Generator T K G) (hτ : τ ∈ Ioo 0 T)
    (hh : ∀ t ∈ Ioc 0 τ, ∀ j ≤ k, ∀ w : X, ‖lower p j (G t w)‖ ≤ L * ‖lower p j w‖) :
    early p k τ L G := by
  intro t ht j hj w
  rcases ht.1.eq_or_lt with rfl|hp
  · have ht' : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) :=
      (hG.cont 0 (left_mem_Ico.mpr hG.time.1)).tendsto.mono_left
        (nhdsWithin_le_of_mem (Ico_mem_nhdsGT hG.time.1))
    have hc : Continuous (fun Z : X →L[ℝ] X => ‖lower p j (Z w)‖) := by fun_prop
    refine le_of_tendsto ((hc.tendsto _).comp ht') ?_
    filter_upwards [Ioo_mem_nhdsGT hτ.1] with t ht
    exact hh t ⟨ht.1,ht.2.le⟩ j hj w
  exact hh t ⟨hp,ht.2⟩ j hj w

end FoldExit.Density
