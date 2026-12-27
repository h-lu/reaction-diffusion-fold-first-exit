module

public import Solution.Alignment.TransientControl

public section

/-! # A single increasing barrier for the slow field and time differences -/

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
variable {w₀ F₀ F₁ G₁ G₂ U₁ U₂ V₁ V₂ : X}
variable {γ A₀ : ℝ} {u₁ v₁ : ℝ → X} {z₀ : ℝ → ℝ}

lemma energy_contact {w : ℝ → X} {b : ℝ → ℝ} {d : X}
    (ht : s < t) (hf : HasDerivWithinAt w d (Iic t) t) (ha : HasDerivAt b L t)
    (hp : 0 < b t) (hprev : ∀ y ∈ Ico s t, ‖w y‖ < b y) (he : ‖w t‖ ≤ b t)
    (hd : inner ℝ d (w t) ≤ M*‖w t‖) (hb : M < L) : ‖w t‖ < b t := by
  refine he.lt_of_ne fun heq => ?_
  have hp' := hp.trans_eq heq.symm
  have hx := left_contact (L := 0) (norm_left_derivative hf hp') ha.hasDerivWithinAt heq (by
    filter_upwards [Ioo_mem_nhdsLT ht] with y hy
    simpa using (hprev y ⟨hy.1.le,hy.2⟩).le)
  rw [sub_zero] at hx
  exact hb.not_ge (hx.trans ((div_le_iff₀ hp').mpr hd))

lemma Dynamics.barrier (q : Dynamics p e σ K s t u₁ v₁ z₀)
    (hp : 0 < p.L) (j : PositiveWeight (μ p 1/2) K A₀ e σ)
    (hu : ‖u₁ s‖ ≤ A₀*σ/η e) (hv : ‖v₁ s‖ ≤ A₀*σ) (hz : |z₀ s| ≤ A₀*σ)
    (hT : T ∈ Icc s t) :
    let B := weight (μ p 1/2) K A₀ e σ s
    ‖v₁ T‖ < B T ∧ |z₀ T| < B T := by
  intro B
  have hc : ContinuousOn B (Icc s T) := fun x _ =>
    (j.derivative s x).choose_spec.1.continuousAt.continuousWithinAt
  have hi := Icc_subset_Icc (le_refl s) hT.2
  have hh := three_levels hT.1 ((q.slowCont.mono hi).norm.sub hc)
    ((q.timeCont.mono hi).abs.sub hc) (continuousOn_const (c := (-1:ℝ)))
  simp only [Pi.sub_apply,sub_neg,sub_nonpos,neg_lt_zero,neg_nonpos,zero_le_one,zero_lt_one,
    and_true,true_implies] at hh
  have h₀ : A₀*σ < B s := (mul_lt_mul_of_pos_right (lt_add_one _) j.cost).trans_eq
    (weight_init _ _ _ _ _ _).symm
  refine hh ⟨hv.trans_lt h₀,hz.trans_lt h₀⟩ ?_
  intro x hx hprev h₁ h₂
  have hxt : x ∈ Ioc s t := ⟨hx.1,hx.2.trans hT.2⟩
  have hb := q.fast_bound hp j hu (Ioc_subset_Icc_self hxt) (by
    intro y hy
    rcases hy.2.eq_or_lt with h|h
    · subst y
      exact h₁
    exact (hprev y ⟨hy.1,h⟩).1.le)
  obtain ⟨d,hd,hr⟩ := weight_rate j hx.1.le hb h₁
  obtain ⟨v,hv',hvv⟩ := q.slow x hxt
  obtain ⟨w,hw,hww⟩ := q.time x hxt
  refine ⟨energy_contact hx.1 hv' hd (j.cost.trans_le (j.lower hx.1.le))
    (fun _ hy => (hprev _ hy).1) h₁ hvv hr,?_⟩
  exact scalar_test (a₀ := 0) hx.1 hw hd (fun _ hy => (hprev _ hy).2) h₂
    (by simpa using hww) (by simpa using hr)

end FoldExit.Alignment
