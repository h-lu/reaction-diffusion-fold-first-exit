module

public import Solution.Alignment.LateMotion

@[expose] public section

/-! # Quantitative monotonicity and motion along each rising arc -/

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

structure Arc (p : Model) (B : Box) (n : ℕ) (e : ℝ) (r : Run) (s δ Y : ℝ) : Prop
    extends Ramp p B n e r s δ where
  eps : 0 < e
  one : 1 ≤ Y
  fast : ContinuousOn r.u (Icc s r.t)
  slow : ContinuousOn r.v (Icc s r.t)
  velocity : regularMotion p n e r s Y

lemma Arc.positive (a : Arc p B n e r s δ Y) (ht : t ∈ Icc s r.t) :
    0 < speedAt p n e r t := by
  have := eta_positive a.eps
  exact (by positivity : 0 < η e^2/16).trans_le (a.speed _ ht)

lemma Arc.cont (a : Arc p B n e r s δ Y) :
    ContinuousOn (mean r) (Icc s r.t) :=
  fun _ ht => (a.deriv _ ht).continuousAt.continuousWithinAt

lemma Arc.gain (a : Arc p B n e r s δ Y) (hu : s ≤ T) (ht : t ≤ r.t) (hh : T ≤ t) :
    η e^2/16*(t-T) ≤ mean r t-mean r T := by
  have hi := Icc_subset_Icc hu ht
  rw [mul_sub]
  exact scalar_majorant (c := fun z => η e^2/16*z) hh (by fun_prop) (a.cont.mono hi)
    (fun x hx => ⟨_,_,by simpa using (hasDerivAt_id' x).const_mul (η e^2/16),
      a.deriv x (hi (Ioo_subset_Icc_self hx)),a.speed x (hi (Ioo_subset_Icc_self hx))⟩)

lemma Arc.strict (a : Arc p B n e r s δ Y) : StrictMonoOn (mean r) (Icc s r.t) := by
  intro x hx y hy hxy
  have := eta_positive a.eps
  exact sub_pos.mp ((mul_pos (by positivity) (sub_pos.mpr hxy)).trans_le
    (a.gain hx.1 hy.2 hxy.le))

lemma NormalMotion.total (a : NormalMotion p n e r t Y) :
    ‖a.U‖ ≤ 3/2*speedAt p n e r t := by
  have hm : avg a.U = speedAt p n e r t := by
    have hx := a.lapU 0
    rw [lp.coeFn_sub,Pi.sub_apply,mu_zero,neg_zero,zero_mul] at hx
    exact sub_eq_zero.mp hx
  have hs := norm_mean_fluct a.U
  have hp : 0 ≤ speedAt p n e r t := by linarith only [a.fluct,norm_nonneg (Q a.U)]
  rw [hm,abs_of_nonneg hp] at hs
  linarith only [hs,a.fluct]

lemma Arc.move (a : Arc p B n e r s δ Y) (ht : t ∈ Icc s r.t) :
    ‖r.u t - r.u s‖ ≤ 2*(mean r t-mean r s) := by
  by_contra! hbad
  obtain ⟨d,hd,hd'⟩ := exists_between (sub_pos.mpr hbad)
  let f := fun x => r.u x - r.u s
  let b := fun x => 2*(mean r x-mean r s)+d
  have hi := Icc_subset_Icc (le_refl s) ht.2
  have hb : ContinuousOn b (Icc s t) :=
    (continuousOn_const.mul ((a.cont.mono hi).sub continuousOn_const)).add continuousOn_const
  have hh : ContinuousOn (fun x => ‖f x‖-b x) (Icc s t) :=
    ((a.fast.mono hi).sub continuousOn_const).norm.sub hb
  obtain ⟨x,hx,he,hp⟩ := first_level ht.1 hh (B := 0) (by simp [f,b,hd])
    (by unfold f b; linarith only [hd'])
  have ht' := hi (Ioc_subset_Icc_self hx)
  obtain ⟨v⟩ := a.velocity x ht'
  have hv : HasDerivAt b (2*speedAt p n e r x) x :=
    (((a.deriv _ ht').sub_const (mean r s)).const_mul 2).add_const d
  have hm := a.strict.monotoneOn (left_mem_Icc.mpr a.time.le) ht' hx.1.le
  have hz : 0 < b x := add_pos_of_nonneg_of_pos
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hm)) hd
  have he' : ‖f x‖ = b x := sub_eq_zero.mp he
  exact he'.not_lt (vector_test (f := f) hx.1 (v.fast.sub_const (r.u s)) hv hz
    (fun y hy => sub_neg.mp (hp y hy)) he'.le
    (v.total.trans_lt (by linarith only [a.positive ht'])))

end FoldExit.Alignment
