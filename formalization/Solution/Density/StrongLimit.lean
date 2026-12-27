module

public import Solution.Density.CoordinateLimit

public section

/-! # Strong convergence from a two-order bound and coordinate convergence -/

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

open FoldExit.Homogeneous FoldExit.Curvature
variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {vs : ι → X}

lemma finite_coordinates (hn : 0 < n) (u : X) :
    ‖proj n u‖^2 = ∑ j ∈ Finset.range n, u j ^ 2 := by
  rw [norm_sq_eq_tsum,tsum_eq_sum (s:=Finset.range n)]
  · apply Finset.sum_congr rfl
    intro j hj
    simp [proj_apply,hn.ne',Finset.mem_range.mp hj]
  intro j hj
  simp [proj_apply,hn.ne',show ¬ j < n from Finset.mem_range.not.mp hj]

lemma coordinate_strong (hl : 0 < p.L)
    (hc : ∀ j, Tendsto (fun i => vs i j) l (𝓝 (u j)))
    (hb : ∀ᶠ i in l, Sob p 2 (vs i) C) :
    Tendsto vs l (𝓝 u) := by
  have hq : Tendsto (q p) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) (frequency_limit hl)
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < ε/3 := by positivity
  obtain ⟨n,hn,hh,ha⟩ := ((eventually_gt_atTop 0).and
    (((hq.const_div_atTop C).eventually_lt_const hp).and
      ((tendsto_proj u).eventually (Metric.ball_mem_nhds _ hp)))).exists
  have ht : Tendsto (fun i => ‖proj n (vs i-u)‖^2) l (𝓝 0) := by
    simp only [finite_coordinates hn,lp.coeFn_sub,Pi.sub_apply]
    have hs := tendsto_finsetSum (Finset.range n) fun j _ => ((hc j).sub_const (u j)).pow 2
    simpa using hs
  filter_upwards [hb,ht.eventually_lt_const (pow_pos hp 2)] with i hi hlt
  have h₁ : ‖proj n (vs i-u)‖ < ε/3 := lt_of_pow_lt_pow_left₀ 2 hp.le hlt
  rw [← projCLM_eq_proj,map_sub,projCLM_eq_proj,projCLM_eq_proj] at h₁
  have h₂ := (gain_tail (k:=0) (l:=1) hi n).norm
  rw [pow_one,high] at h₂
  rw [dist_eq_norm] at ha
  rw [dist_eq_norm]
  have heq : vs i-u = (vs i-proj n (vs i))+(proj n (vs i)-proj n u)+(proj n u-u) := by abel
  rw [heq]
  exact (norm_add_le _ _).trans_lt ((add_le_add (norm_add_le _ _) le_rfl).trans_lt
    (by linarith only [h₂,hh,h₁,ha]))

lemma strong_sob (hl : 0 < p.L)
    (hc : ∀ j, Tendsto (fun i => vs i j) l (𝓝 (u j)))
    (hb : ∀ᶠ i in l, Sob p (k+2) (vs i) C) (hδ : 0 < δ) :
    ∀ᶠ i in l, Sob p k (vs i-u) δ := by
  have ht := coordinate_strong hl hc (hb.mono fun _ hi => hi.drop (by omega))
  obtain ⟨a,ha,hs⟩ := small_from_tail hl k (C+C) hδ
  by_cases hn : l = ⊥
  · simp [hn]
  have : NeBot l := ⟨hn⟩
  have hu := sob_limit ht tendsto_const_nhds hb
  filter_upwards [hb,ht.eventually (Metric.ball_mem_nhds u ha)] with i hi hle
  rw [dist_eq_norm] at hle
  simpa only [flat_zero,sub_zero] using hs (c:=0) (sob_sub hi hu)
    (by rw [flat_zero,sub_zero]; exact hle.le)

end FoldExit.Density
