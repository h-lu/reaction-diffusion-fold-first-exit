module

public import Solution.Alignment.IndividualBounds

public section

/-! # Reaction of equal-mean profiles with a small coefficient in the fast variable -/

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

lemma common_force (q : Shadow ip e u v Y) (q' : Shadow ip e u' v' Y)
    (ha : avg u = avg u') (H : OperatorWindow ip) (j : SurfaceBounds ip.rp.fc K)
    (he : 3*H.Fbound*Y*K*e ≤ μ p 1/8) :
    ‖F p 0 e u v-F p 0 e u' v'‖ ≤ μ p 1/4*‖u-u'‖ +
      (μ p 1/8*K+μ p 1/8+H.Fbound*K)*‖v-v'‖ := by
  have hf := H.hF
  have hm := mu_nonneg p 1
  have hv := norm_nonneg (v-v')
  have hu := norm_nonneg (u-u')
  have hg : ‖refU ip u v-refU ip u' v'‖ ≤ K*‖v-v'‖ :=
    (j.pair 0 (a := avg u) (b := avg u') (hist_mem.mp (domain_hist q.path))
      (hist_mem.mp (domain_hist q'.path)) (by simp [ha,Prod.norm_def])).1
  have hr : ‖Transport.residual ip u v-Transport.residual ip u' v'‖ ≤ ‖u-u'‖+K*‖v-v'‖ := by
    rw [Transport.residual,Transport.residual,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hg)
  have hh : ‖F p 0 0 (refU ip u v) v-F p 0 0 (refU ip u' v') v'‖ ≤ H.Fbound*(K*‖v-v'‖) := by
    refine (reaction_lip (H.fast 0) (joint_zero_mem q.graph q.slow)
      (joint_zero_mem q'.graph q'.slow)).trans (mul_le_mul_of_nonneg_left ?_ hf.le)
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
    have h₀ := le_mul_of_one_le_left hv j.one
    exact max_le (hv.trans h₀) (max_le hg h₀)
  have hi := q.reaction q' j H (le_add_of_nonneg_right hv) (le_add_of_nonneg_left hu)
  rw [show F p 0 e u v-F p 0 e u' v' = (inc ip e u v-inc ip e u' v')+
    (F p 0 0 (refU ip u v) v-F p 0 0 (refU ip u' v') v') by unfold inc; abel]
  refine (norm_add_le _ _).trans ((add_le_add hi hh).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hr hm,mul_le_mul_of_nonneg_right he (add_nonneg hu hv)]

end FoldExit.Alignment
