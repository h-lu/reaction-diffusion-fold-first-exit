module

public import Solution.Alignment.HitEstimate

public section

/-! # Uniform bounds during the matched part of the flight -/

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

lemma fast_intermediate (j : PositiveWeight γ K A₀ e σ) (hu : η e ≤ 1) (ht : s ≤ t)
    (hd : η e*(t-s) ≤ radius+2) :
    fastFactor γ (t-s)*(A₀*σ/η e) + 2*K/γ*weight γ K A₀ e σ s t ≤
      (A₀+(2*K/γ+1)*weightBound γ K A₀)*(σ/η e) := by
  have hg := j.gap
  have hp := eta_positive j.eps
  have hk := zero_lt_one.trans_le j.one
  have ha := j.init
  have hs := j.cost
  have hw := weightBound_pos hg j.one ha
  have hf : fastFactor γ (t-s) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le) (sub_nonneg.mpr ht))
  rw [add_mul A₀,mul_div_assoc A₀]
  refine add_le_add (mul_le_of_le_one_left (by positivity) hf) ?_
  rw [mul_assoc (2*K/γ+1)]
  have hh := le_div_self hs.le hp hu
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
    ((j.upper hd).trans (mul_le_mul_of_nonneg_left hh hw.le)) (hs.le.trans (j.lower ht))
    (by positivity)

lemma StartData.middle (q : StartData P δ K Y L T o) (hk : 0 < K)
    (ht : t ∈ Icc T P.run.t) :
    let D := midCost p K Y L
    ‖matchedU P o t‖ ≤ D*(σ/η e) ∧ ‖matchedV P o t‖ ≤ D*σ ∧ |timeGap e o t| ≤ D*σ := by
  have hw := q.weights hk
  have hp := ip.rp.fc.fb.hL
  have hh := q.dynamics.barrier hp hw q.fast q.slow q.cost ht
  have hd := (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl T))
    (eta_positive P.param.1).le).trans q.duration.2
  have hu := q.dynamics.fast_bound hp hw q.fast ht (fun _ hy =>
    (q.dynamics.barrier hp hw q.fast q.slow q.cost ⟨hy.1,hy.2.trans ht.2⟩).1.le)
  have h₁ := (hw.upper hd).trans (mul_le_mul_of_nonneg_right
    (midCost_spec hp hk q.finite.one q.one) P.pos.le)
  exact ⟨hu.trans (fast_intermediate hw (eta_unit P) ht.1 hd),
    hh.1.le.trans h₁,hh.2.le.trans h₁⟩

lemma Arc.both (a : Arc p B n e r s δ Y) (he : e ≤ 1)
    (ht : t ∈ Icc s r.t) (ht' : t' ∈ Icc s r.t) (hT : e*|t-t'| ≤ A) :
    ‖r.u t-r.u t'‖ ≤ Y*(A/e) ∧ ‖r.v t-r.v t'‖ ≤ Y*(A/e) := by
  wlog hh : t' ≤ t generalizing t t'
  · rw [norm_sub_rev,norm_sub_rev (r.v t)]
    rw [abs_sub_comm] at hT
    exact this ht' ht hT (le_of_not_ge hh)
  obtain ⟨hu,hv⟩ := a.displacement ht'.1 ht.2 hh
  rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hT
  have hy := zero_le_one.trans a.one
  have hd := (le_div_iff₀' a.eps).mpr hT
  exact ⟨hu.trans (mul_le_mul_of_nonneg_left hd hy),hv.trans
    (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (sub_nonneg.mpr hh) he).trans hd) hy)⟩

end FoldExit.Alignment
