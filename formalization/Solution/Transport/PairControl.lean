module

public import Solution.Transport.PathMotion

@[expose] public section

/-! # Uniform data for the transverse comparison -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Transport
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Paths h l e σ}

structure Control (h : Setup ip B m E b θ I) (l : ℕ) (H : OperatorWindow ip) where
  Y : ℝ
  K : ℝ
  L : ℝ
  M : ℝ
  J : ℝ
  pair : PairBounds h l H Y
  surface : SurfaceBounds ip.rp.fc K
  hl : 0 < L
  hm : 0 < M
  hj : 0 < J
  start : ∀ {e σ : ℝ} (P : Paths h l e σ),
    θ/e ≤ P.stop ∧ atDistance p 0 P.run P.full (θ/e) (J*σ)
  velocity : ∀ {e σ : ℝ} (P : Paths h l e σ) {t A : ℝ}, t ∈ Icc (θ/e) P.stop →
    0 ≤ A → history P t A → ∀ (a : Motion p P.n e P.run t Y) (b : Motion p 0 e P.full t Y),
      ‖a.V-b.V‖ ≤ L*(σ+A)
  tail : ∀ {e σ : ℝ} (P : Paths h l e σ) {t : ℝ}, t ∈ Icc (θ/e) P.stop →
      ‖high P.n (F p 0 e (P.run.u t) (P.run.v t))‖ ≤ M*σ^2

lemma control_exists (h : Setup ip B m E b θ I) (l : ℕ) (H : OperatorWindow ip) :
    Nonempty (Control h l H) := by
  obtain ⟨Y,hy⟩ := pair_bounds h l H
  obtain ⟨K,hk⟩ := surface_bounds ip.rp.fc
  obtain ⟨L,hl,hv⟩ := velocity_lift h l
  obtain ⟨M,hm,ht⟩ := reaction_tail h l
  obtain ⟨J,hj,hs⟩ := interval_start h l
  refine ⟨⟨Y,K,L,M,J,hy,hk,hl,hm,hj,?_,?_,ht⟩⟩
  · intro e σ P
    have := div_pos h.width.pos P.param.1
    exact ⟨(hs P).1,(hs P).2 _ (right_mem_Icc.mpr (by linarith))⟩
  intro e σ P t A ht ha hh a b
  rw [norm_sub_rev]
  exact hv P ht ha hh _ _ a.lapV b.lapV

def gap (P : Paths h l e σ) (t : ℝ) := remPath ip P.run t - remPath ip P.full t

lemma gap_continuous (P : Paths h l e σ) (ht : t ∈ Icc (θ/e) P.stop) :
    ContinuousOn (gap P) (Icc (θ/e) t) :=
  ((rem_continuous P.first).mono (Icc_subset_Icc (div_pos h.width.pos P.param.1).le
    (P.times ht).1.2)).sub
    ((rem_continuous P.second).mono (Icc_subset_Icc (div_pos h.width.pos P.param.1).le
      (P.times ht).2.2))

lemma Control.initial (c : Control h l H) (g : Ready P H) :
    ‖gap P (θ/e)‖ ≤ (1+c.K)*c.J*σ := by
  obtain ⟨ht,hd⟩ := c.start P
  obtain ⟨q,q'⟩ := c.pair.shadows g (left_mem_Icc.mpr ht)
  have hu := hd.fast.norm
  have hv := hd.slow.norm
  rw [norm_sub_rev] at hu hv
  unfold gap remPath residual
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hu (q.dist q' c.surface hu hv)).trans_eq (by ring))

end FoldExit.Transport
