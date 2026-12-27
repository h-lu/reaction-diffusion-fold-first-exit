module

public import Solution.Inner.SpatialBound

@[expose] public section

/-! # Selecting a radius for the second spatial norm of the slow source -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}

structure SpatialWindow (ip : IncomingParams p) where
  E : ℝ
  C : ℝ
  K : ℝ
  hE : 0 < E
  hC : 0 < C
  hK : 0 < K
  slow : ∀ (n : ℕ) (e : ℝ) (u v : X) (A B : ℝ), e ∈ Icc 0 E → ‖u‖ < ip.R_inc → ‖v‖ < ip.R_inc →
    SpatialBound p u A → SpatialBound p v B →
    SpatialBound p (G p n e u v) (C*(1+A^2+B^2))
  fast : ∀ {n : ℕ} {e t : ℝ} {a : X} {u v : ℝ → X},
    e ∈ Icc 0 ip.e_safe → 1 ≤ t →
    mild p n 1 0 (Icc 0 t) a (fun s => F p n e (u s) (v s)) u →
    ContinuousOn v (Icc 0 t) →
    (∀ s ∈ Icc 0 t, ‖u s‖ < ip.R_inc ∧ ‖v s‖ < ip.R_inc) →
    SpatialBound p (u t) K

lemma fast_smoothing (ip : IncomingParams p) :
    ∃ K > (0:ℝ), ∀ {n : ℕ} {e t : ℝ} {a : X} {u v : ℝ → X},
    e ∈ Icc 0 ip.e_safe → 1 ≤ t →
    mild p n 1 0 (Icc 0 t) a (fun s => F p n e (u s) (v s)) u →
    ContinuousOn v (Icc 0 t) →
    (∀ s ∈ Icc 0 t, ‖u s‖ < ip.R_inc ∧ ‖v s‖ < ip.R_inc) →
    SpatialBound p (u t) K := by
  obtain ⟨C,hC,h⟩ := mild_normS2_bound
  have hp := fastMax_pos ip
  have := ip.hR_inc_pos
  refine ⟨C*(2*ip.R_inc+3*fastMax ip),by positivity,?_⟩
  intro n e t a u v he ht hm hc hb
  have hl := sub_nonneg.mpr ht
  have hr := sub_lt_self t one_pos
  have hu := mild_restrict_right zero_le_one hl hr.le hm
  have hs : Icc (t-1) t ⊆ Icc 0 t := Icc_subset_Icc_left hl
  have hf := fast_continuous ip.rp.fc.fb.hL n hm.2.1 hc
    (fun s hs => ip.hsafe_ball e he _ _ (hb s hs).1 (hb s hs).2)
  obtain ⟨ha,hk⟩ := h one_pos hr hp.le hu (hf.mono hs)
    (fun s hx => fastMax_bound ip n he (hb s (hs hx)).1 (hb s (hs hx)).2)
    t ⟨hr,le_rfl⟩
  refine ⟨ha,hk.trans ?_⟩
  rw [show t-(t-1)=1 by ring,one_mul,Real.one_rpow,Real.sqrt_one,div_one]
  exact mul_le_mul_of_nonneg_left (by linarith only [(hb (t-1) ⟨hl,hr.le⟩).1]) hC.le

lemma uniform_restrict {b R : ℝ} (u : UniformPath ip b M)
    (hr : 0 < R) (hR : R ≤ ip.R_inc) : UniformPath (ip.withRadius hr hR) b M := by
  refine ⟨u.pos,?_⟩
  intro D n c σ z w h
  let D' : LagBall ip := ⟨D.R,D.L,D.hR,D.hL,D.hinc.trans hR,
    fun n _ _ ha hv => (D.graph n ha hv).trans_le hR,D.taylor⟩
  exact u.near (D := D') (n := n) (z := z) (w := w) (c := c) (σ := σ)
    ⟨h.red,h.lo,h.hi,h.small,h.path,h.fluct,h.strip⟩

theorem spatial_window (ha : admissible p) :
    ∃ ip : IncomingParams p, Nonempty (OperatorWindow ip) ∧ Nonempty (SpatialWindow ip) ∧
      ∃ b₀ > (0:ℝ), ∀ b ∈ Ioo 0 b₀, ∃ M, UniformPath ip b M := by
  obtain ⟨ip,⟨A⟩,l,hl,h⟩ := uniform_path ha
  obtain ⟨R,hr,hR,E,hE,_,C,hC,hg⟩ := G_normS2_bound ip ha
  obtain ⟨K,hK,hf⟩ := fast_smoothing (ip.withRadius hr hR)
  refine ⟨ip.withRadius hr hR,⟨A.restrict hr hR⟩,⟨⟨E,C,K,hE,hC,hK,?_,hf⟩⟩,l,hl,?_⟩
  · intro n e u v a b he hu hv h₁ h₂
    obtain ⟨hs,hb⟩ := hg n e u v he hu hv h₁.summable h₂.summable
    exact ⟨hs,hb.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁.norm 2))
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₂.norm 2)) hC.le)⟩
  intro b hb
  obtain ⟨M,u⟩ := h b hb
  exact ⟨M,uniform_restrict u hr hR⟩

end FoldExit.Inner
