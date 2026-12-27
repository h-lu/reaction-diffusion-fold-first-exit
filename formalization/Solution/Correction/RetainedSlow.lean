module

public import Solution.Correction.ReactionGap

public section

/-! # The retained slow discrepancy with zero initial condition -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Correction
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
variable {H : Patch h}

lemma slow_projection (p : Model) (n : ℕ) (u v u' v' : X) :
    proj n (G p 0 0 u' v')-G p n 0 u v =
      proj n (Q (react p p.g 0 u' v'-react p p.g 0 u v)) := by
  rw [G,G,proj_zero,← projCLM_eq_proj,map_add,projCLM_eq_proj,proj_flat,
    projCLM_eq_proj,add_sub_add_left_eq_sub,← QCLM_eq_Q (react p p.g 0 u' v'-_),
    map_sub,QCLM_eq_Q,QCLM_eq_Q,← projCLM_eq_proj n (_-_),map_sub,
    projCLM_eq_proj,projCLM_eq_proj]
  rfl

lemma Patch.slow_retained (H : Patch h) :
    ∃ L > (0:ℝ), ∀ n, ∀ x ∈ ball p B, tiny p B.b H.d x → ∀ t ∈ Icc 0 H.d,
      ‖lower p (order p) (proj n (redForce ip m 0 x t)-redForce ip m n x t)‖ ≤
        L*(distance p m n x t+scale p n) := by
  obtain ⟨L,hL,hf⟩ := H.local_reaction_gap h.W.region.slow
  refine ⟨L,hL,?_⟩
  intro n x hx hy t ht
  rw [redForce,redForce,slowAt,slowAt,slow,slow,slow_projection,lower_proj,lower_Q]
  exact (norm_proj_le _ _).trans ((norm_Q_le _).trans (hf n x hx hy t ht))

lemma mild_majorant (hm : mild p n 1 0 (Icc 0 T) w V U) (ht : t ∈ Icc 0 T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) (hb : ∀ s ∈ Icc 0 T, ‖V s‖ ≤ f s) :
    ‖U t‖ ≤ ‖w‖ + ∫ s in (0:ℝ)..t, f s := by
  have he := (hm.2.2 t ht).2.2
  dsimp only at he
  rw [sub_zero,one_mul] at he
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (norm_heat_le p ht.1 w) ?_)
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ ?_)
    ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  intro s hs
  exact (norm_heat_le p (mul_nonneg zero_le_one (sub_nonneg.mpr hs.2)) _).trans
    (hb s ⟨hs.1.le,hs.2.trans ht.2⟩)

lemma Patch.retained (H : Patch h) :
    ∃ L > (0:ℝ), ∀ n, ∀ x ∈ ball p B, tiny p B.b H.d x → ∀ t ∈ Icc 0 H.d,
      ‖lower p (order p) (proj n (slowPath p m 0 x t)-slowPath p m n x t)‖ ≤
        L*scale p n+L*∫ s in (0:ℝ)..t, distance p m n x s := by
  obtain ⟨L,hL,hb⟩ := H.slow_retained
  refine ⟨L,hL,?_⟩
  intro n x hx hy t ht
  have hm := Incoming.mild_sub (projected_mild zero_le_one (H.equation 0 hx) n) (H.equation n hx)
  have hc := H.continuous_distance n hx
  have hh : ContinuousOn (fun s => L*(distance p m n x s+scale p n)) (Icc 0 H.d) :=
    (hc.add continuousOn_const).const_mul L
  have hi := mild_majorant (lower_mild zero_le_one hm (order p)) ht hh (hb n x hx hy)
  rw [datum,datum,proj_zero,sub_self,map_zero,norm_zero,zero_add,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      ((hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_add,add_comm] at hi
  exact hi.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (scale_pos _ _).le (ht.2.trans (H.one hx))) hL.le) le_rfl)

end FoldExit.Correction
