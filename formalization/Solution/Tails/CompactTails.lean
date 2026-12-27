module

public import Solution.Tails.MultiplierGerm

@[expose] public section

/-! # Small initial tails, uniformly over compact sets in the entrance topology -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Tails
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}

lemma high_down (hh : 1 ≤ p.h) (w : X) (N : ℕ) :
    high N (down p w) = down p (high N w) := by
  ext j
  rw [high_mode,← downCLM_eq_down hh,← downCLM_eq_down hh,downCLM,
    diagCLM_apply,diagCLM_apply,high_mode]
  split <;> simp

lemma compact_high {K : Set X} (hc : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ w ∈ K, ‖high N w‖ ≤ δ := by
  obtain ⟨F,_,hf,h⟩ := finite_cover_balls_of_compact hc (half_pos hδ)
  have hs : ∀ᶠ N in atTop, ∀ y ∈ F, ‖high N y‖ ≤ δ/2 := by
    rw [eventually_all_finite hf]
    intro y _
    filter_upwards [(tendsto_proj y).eventually (Metric.ball_mem_nhds _ (half_pos hδ))]
      with N hN
    rw [dist_comm,dist_eq_norm] at hN
    exact hN.le
  filter_upwards [hs] with N hN
  intro w hw
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (h hw)
  rw [Metric.mem_ball,dist_eq_norm] at hy'
  have hd := (high_norm N (w-y)).trans hy'.le
  rw [← high_apply,map_sub,high_apply,high_apply] at hd
  exact (norm_le_norm_sub_add _ (high N y)).trans ((add_le_add hd (hN _ hy)).trans_eq
    (add_halves δ))

lemma compact_initial (hh : 1 ≤ p.h) (hc : IsCompact U) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ x ∈ U,
      Fields p (p.h-1) (high N (down p x.1)) (high N (down p x.2)) δ := by
  filter_upwards [compact_high (hc.image continuous_fst) hδ,compact_high (hc.image continuous_snd) hδ]
    with N hu hv
  intro x hx
  rw [high_down hh,high_down hh]
  exact ⟨(sob_down hh _).mono (hu _ (mem_image_of_mem _ hx)),
    (sob_down hh _).mono (hv _ (mem_image_of_mem _ hx))⟩

lemma small_fraction (hL : 0 < p.L) (C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, 0 < N ∧ C/μ p N ≤ δ ∧ C/q p N ≤ δ := by
  obtain ⟨n,hn,h⟩ := Wave.mu_large hL (C/δ)
  filter_upwards [eventually_ge_atTop n] with N hN
  have hp := hn.trans_le hN
  exact ⟨hp,(div_le_iff₀ (mu_pos hL hp)).mpr ((div_le_iff₀' hδ).mp (h N hN)),
    (div_le_iff₀ (q_pos p N)).mpr ((div_le_iff₀' hδ).mp ((h N hN).trans
      (le_add_of_nonneg_left zero_le_one)))⟩

def smallTails (p : Model) (B : Box) (m : Family) (E : ℝ) (U : Set Input) (k : ℕ) :=
  ∀ δ > (0:ℝ), ∀ᶠ N in atTop, ∀ n, ∀ x ∈ U ∩ ball p B, ∀ e ∈ Ioo 0 E,
    let r := m.run n e x
    ∀ t ∈ Icc 0 r.t, Fields p k (high N (r.u t)) (high N (r.v t)) δ

lemma small_early (hδ : 0 < δ) (hs : 0 ≤ s) (hb : C/μ p N ≤ δ/2) :
    Real.exp (-μ p N*s)*(δ/2) + C/μ p N ≤ δ := by
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mu_nonneg p N)) hs)
  exact (add_le_add (mul_le_of_le_one_left (half_pos hδ).le he) hb).trans_eq (add_halves _)

theorem compact_fields (H : IncomingBox ip B m E D S J q₀) (hh : 1 ≤ p.h)
    (h : smoothBounds p B m E (p.h-1)) (hc : IsCompact U) : smallTails p B m E U (p.h-1) := by
  obtain ⟨C,_,hb⟩ := h.1
  intro δ hδ
  filter_upwards [compact_initial hh hc (half_pos hδ),small_fraction ip.rp.fc.fb.hL C (half_pos hδ)]
    with N hi hN
  intro n x hx e he r t ht
  have h₀ := hi x hx.1
  obtain ⟨hu,hv⟩ := early_tails (H.entry n x hx.2 e he) hN.1 ht
    (fun s hs => hb n x hx.2 e he s ⟨hs.1,hs.2.trans ht.2⟩) h₀.fast h₀.slow
  exact ⟨hu.mono (small_early hδ ht.1 hN.2.1),
    hv.mono (small_early hδ (mul_nonneg he.1.le ht.1) hN.2.1)⟩

end FoldExit.Tails
