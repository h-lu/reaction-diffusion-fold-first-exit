module

public import Solution.Correction.PairEquations

public section

/-! # Reduced velocity at positive times with rough initial data -/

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

lemma shift_velocity (hl : lap p v (w-u)) :
    lower p 2 w = lower p 2 (v+u)-v := by
  have hh := lap_identity (v := u-w) (by rwa [neg_sub] : lap p v (-(u-w))) 0
  rw [lower_zero,zero_add,map_add,map_sub] at hh
  rw [map_add]
  conv_rhs => rhs; rw [hh]
  abel

lemma Patch.pair_slow (H : Patch h) :
    ∃ C > (0:ℝ), ∀ {n x t}, OnPatch H n x t →
      Smooth p (errorWeight p m n x t) (slowPath p m n x t) (slowPath p m 0 x t) C := by
  let A := fieldBound p B H.δ
  have ha : 0 < A := H.bound_pos
  have hi : A ≤ A+1 := le_add_of_nonneg_right zero_le_one
  refine ⟨A+1,by positivity,?_⟩
  intro n x t a
  refine ⟨(a.zone n).fields.slow.mono hi,(a.zone 0).fields.slow.mono hi,?_⟩
  exact (le_add_of_nonneg_right (a := distance p m n x t) (scale_pos p n).le).trans
    (le_mul_of_one_le_left (error_pos _ _ _ _ _).le (le_add_of_nonneg_left ha.le))

lemma Patch.pair_force (H : Patch h) :
    ∃ C > (0:ℝ), ∀ {n x t}, OnPatch H n x t →
      Weak p (errorWeight p m n x t) (redForce ip m n x t) (redForce ip m 0 x t) C := by
  obtain ⟨A,ha,hu⟩ := H.pair_field h.W.region.slow
  refine ⟨1+(A+A),by positivity,?_⟩
  intro n x t a
  have hf := project_gap h.hh (below_error (le_refl (errorWeight p m n x t)))
    ((hu a le_rfl).lower (Nat.le_add_right _ 2))
  have hs : Sob p (order p) (flat (-1)) 1 := by simpa using sob_flat p (order p) (-1)
  have hb : Weak p (errorWeight p m n x t) (flat (-1)) (flat (-1)) 1 := by
    exact ⟨hs,hs,by rw [sub_self,map_zero,norm_zero,one_mul]; exact (error_pos _ _ _ _ _).le⟩
  exact hb.add hf

lemma OnPatch.velocity (a : OnPatch H n x t) (ht : 0 < t) (j : ℕ) :
    ∃ w : X, proj j w = w ∧ lap p (slowPath p m j x t) (w-redForce ip m j x t) := by
  obtain ⟨w,hp,hl,_⟩ := (input_red h.H j a.member).velocity
    ⟨ht,a.time.2.trans_lt (H.stop j a.member)⟩
  exact ⟨w,hp,hl⟩

theorem Patch.pair_velocity (H : Patch h) :
    ∃ C > (0:ℝ), ∀ {n x t}, OnPatch H n x t → 0 < t →
      ∃ w w' : X, proj n w = w ∧ lap p (slowPath p m n x t) (w-redForce ip m n x t) ∧
        lap p (slowPath p m 0 x t) (w'-redForce ip m 0 x t) ∧
        Rough p (errorWeight p m n x t) w w' C := by
  obtain ⟨A,ha,hv⟩ := H.pair_slow
  obtain ⟨C,hc,hf⟩ := H.pair_force
  refine ⟨A+C+A,by positivity,?_⟩
  intro n x t a ht
  obtain ⟨w,hp,hl⟩ := a.velocity ht n
  obtain ⟨w',_,hl'⟩ := a.velocity ht 0
  refine ⟨w,w',hp,hl,hl',?_⟩
  rw [Rough,shift_velocity hl,shift_velocity hl']
  exact (asRough (((hv a).lower (Nat.le_add_right _ 2)).add (hf a))).sub (hv a)

end FoldExit.Correction
