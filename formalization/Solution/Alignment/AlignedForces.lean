module

public import Solution.Alignment.CommonMeanForce

@[expose] public section

/-! # Source comparisons for the finite and full paths at equal means -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Alignment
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
variable {P : Transport.Paths h l e σ}
open FoldExit.Transport FoldExit.AiryPole FoldExit.AiryAsymp
variable {G₀ : SpatialWindow ip} {a U D₁ δ ξ τ : ℝ} {q : ScalarData} {g : Chart}
open FoldExit.Crossing
variable {u₀ v₀ f g₀ Z : X} {N₀ R₀ : ℝ}
variable {o : ℝ → ℝ} {s' t' : ℝ} {m₀ : ℕ}

structure SourcePair (p : Model) (n : ℕ) (e σ : ℝ) (u v u' v' : X) (L : ℝ) : Prop where
  equal : avg u = avg u'
  fast : ‖F p n e u v - F p 0 e u' v'‖ ≤ μ p 1/4*‖u-u'‖ + L*(‖v-v'‖+σ)
  slow : ‖G p n e u v - G p 0 e u' v'‖ ≤ L*(‖u-u'‖+‖v-v'‖+σ)

def forceControl (P : Paths h l e σ) (L : ℝ) :=
  ∀ t ∈ Icc (θ/e) P.run.t, ∀ t' ∈ Icc (θ/e) P.full.t, mean P.run t = mean P.full t' →
    SourcePair p P.n e σ (P.run.u t) (P.run.v t) (P.full.u t') (P.full.v t') L

lemma source_pair (q : Shadow ip e u v Y) (q' : Shadow ip e u' v' Y)
    (ha : avg u = avg u') (H : OperatorWindow ip) (j : SurfaceBounds ip.rp.fc K)
    (he : 3*H.Fbound*Y*K*e ≤ μ p 1/8) (hs : 0 ≤ σ)
    (hf : ‖F p n e u v-F p 0 e u v‖ ≤ M*σ) (hg : ‖G p n e u v-G p 0 e u v‖ ≤ M*σ)
    (h₁ : μ p 1/8*K+μ p 1/8+H.Fbound*K ≤ L) (h₂ : H.Gbound ≤ L) (h₃ : M ≤ L) :
    SourcePair p n e σ u v u' v' L := by
  have hu := norm_nonneg (u-u')
  have hv := norm_nonneg (v-v')
  have h' := mul_le_mul_of_nonneg_right h₃ hs
  refine ⟨ha,?_,?_⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add hf (common_force q q' ha H j he)).trans ?_)
    linarith only [h',mul_le_mul_of_nonneg_right h₁ hv]
  have hh : ‖G p 0 e u v - G p 0 e u' v'‖ ≤ H.Gbound*(‖u-u'‖+‖v-v'‖) := by
    refine (reaction_lip (H.slow 0) q.joint q'.joint).trans (mul_le_mul_of_nonneg_left ?_ H.hG.le)
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
    exact max_le (add_nonneg hu hv) (max_le (le_add_of_nonneg_right hv) (le_add_of_nonneg_left hu))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hg hh).trans ?_)
  linarith only [h',mul_le_mul_of_nonneg_right h₂ (add_nonneg hu hv)]

theorem source_family (h : Setup ip B m E b θ I) (H : OperatorWindow ip) (l : ℕ) :
    ∃ L ≥ (1:ℝ), μ p 1/4 ≤ L ∧ ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ {σ} (P : Paths h l e σ), σ^2 ≤ e → forceControl P L := by
  obtain ⟨Y,hy,hb⟩ := individual_shadows h l
  obtain ⟨K,j⟩ := surface_bounds ip.rp.fc
  obtain ⟨M,hm,ht⟩ := displacement_tail h l
  let L := max (max 1 (μ p 1/4)) (max (μ p 1/8*K+μ p 1/8+H.Fbound*K) (max H.Gbound M))
  have hp := mu_pos ip.rp.fc.fb.hL one_pos
  have h₀ : 0 < μ p 1/8 := by positivity
  have ha : Tendsto (fun e => 3*H.Fbound*Y*K*e) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul
      (3*H.Fbound*Y*K)
  refine ⟨L,le_max_of_le_left (le_max_left _ _),le_max_of_le_left (le_max_right _ _),?_⟩
  filter_upwards [Ioo_mem_nhdsGT ip.hR_inc_pos,ha.eventually_lt_const h₀]
    with e he hh σ P hs t hu t' hv hq
  obtain ⟨q,q'⟩ := hb P he.2 hs hu hv
  obtain ⟨hf,hg⟩ := ht P hu
  exact source_pair q q' hq H j hh.le P.pos.le hf hg
    (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

end FoldExit.Alignment
