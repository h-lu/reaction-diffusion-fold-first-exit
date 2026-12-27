module

public import Solution.Separation.SignalScale

@[expose] public section

/-! # Choosing between slow and fast perturbations on a joint subsequence -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Separation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}

lemma extended_subsequence (hg : ∀ᶠ i in atTop, 0 ≤ g i) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ l, allowed l ∧ approaches (g ∘ φ) l := by
  by_cases ht : Tendsto g atTop atTop
  · exact ⟨id,tendsto_id,none,trivial,ht⟩
  rw [tendsto_atTop] at ht
  push Not at ht
  obtain ⟨M,hM⟩ := ht
  have hb : ∃ᶠ i in atTop, g i ∈ Icc 0 M :=
    (hM.and_eventually hg).mono fun _ hi => ⟨hi.2,hi.1.le⟩
  obtain ⟨a,ha,φ,hφ,hv⟩ := isCompact_Icc.tendsto_subseq' hb
  exact ⟨φ,hφ.tendsto_atTop,some a,ha.1,hv⟩

lemma positive_subsequence (hg : ∀ᶠ i in atTop, 0 ≤ g i) (ht : ¬ Tendsto g atTop (𝓝 0)) :
    ∃ c > (0:ℝ), ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ i, c ≤ g (φ i) := by
  rw [Metric.tendsto_nhds] at ht
  push Not at ht
  obtain ⟨c,hc,hf⟩ := ht
  obtain ⟨φ,hφ,hs⟩ := exists_seq_forall_of_frequently (hf.and_eventually hg)
  refine ⟨c,hc,φ,hφ,fun i => ?_⟩
  simpa only [dist_zero_right,Real.norm_of_nonneg (hs i).2] using (hs i).1

def regime (p : Model) (fast : Bool) (d : ℕ) (N : ℕ → ℕ) (e : ℕ → ℝ) :=
  if fast then 0 < d else Tendsto (fun i => e i*q p (N i)^d) atTop (𝓝 0)

lemma choose_kind (p : Model) (d : ℕ) (N : ℕ → ℕ) (he : Tendsto e atTop (𝓝[>] 0)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ fast, regime p fast d (N ∘ φ) (e ∘ φ) ∧
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, resolution p (N (φ i)) d (e (φ i)) ≤
      C*factor p fast d (N (φ i)) (e (φ i)) := by
  let g := fun i => e i*q p (N i)^d
  by_cases ht : Tendsto g atTop (𝓝 0)
  · refine ⟨id,tendsto_id,false,ht,2,by norm_num,?_⟩
    exact (ht.eventually (gt_mem_nhds one_pos)).mono fun _ hi => slow_cover hi.le
  have hd : 0 < d := Nat.pos_of_ne_zero (by
    intro h
    apply ht
    simpa only [g,h,pow_zero,mul_one] using
      (show Tendsto e atTop (𝓝 0) from tendsto_nhdsWithin_iff.mp he |>.1))
  have hg : ∀ᶠ i in atTop, 0 ≤ g i :=
    (tendsto_nhdsWithin_iff.mp he).2.mono fun i hi =>
      mul_nonneg (show 0 < e i from hi).le (pow_nonneg (q_pos _ _).le _)
  obtain ⟨c,hc,φ,hφ,hv⟩ := positive_subsequence hg ht
  exact ⟨φ,hφ,true,hd,c⁻¹+1,by positivity,Eventually.of_forall fun i => fast_cover hc (hv i)⟩

end FoldExit.Separation
