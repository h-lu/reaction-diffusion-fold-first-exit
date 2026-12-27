module

public import Solution.Alignment.MatchedPath

public section

/-! # Returning to the same time before the earlier hit -/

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

lemma scale_shift (P : Paths h l e σ) :
    σ ≤ σ/η e ∧ σ/η e ≤ σ/e := by
  have hp := eta_positive P.param.1
  have he := (eta_cube P.param.1).symm.le.trans
    (pow_le_of_le_one hp.le (eta_unit P) (by decide))
  exact ⟨le_div_self P.pos.le hp (eta_unit P),div_le_div_of_nonneg_left P.pos.le P.param.1 he⟩

lemma StartData.after (q : StartData P δ K Y L T o) (hk : 0 < K)
    (ht : t ∈ Icc T P.stop) :
    atDistance p 0 P.run P.full t ((1+Y)*midCost p K Y L*(σ/e)) := by
  have hu : t ∈ Icc T P.run.t := ⟨ht.1,(le_min_iff.mp ht.2).1⟩
  have hv : t ∈ Icc (joinAt P δ) P.full.t :=
    ⟨q.start.1.trans ht.1,(le_min_iff.mp ht.2).2⟩
  have hh := q.middle hk hu
  have hm := hh.2.2
  rw [timeGap,abs_mul,abs_of_pos P.param.1] at hm
  have hd := q.full.both P.unit hv (q.clock.range hu) hm
  have hc := (midCost_pos ip.rp.fc.fb.hL hk q.finite.one q.one).le
  have hs := scale_shift P
  have h₁ := hh.1.trans (mul_le_mul_of_nonneg_left hs.2 hc)
  have h₂ := hh.2.1.trans (mul_le_mul_of_nonneg_left (hs.1.trans hs.2) hc)
  refine field_dist.mpr ⟨?_,?_⟩
  · have h₃ := hd.1
    rw [norm_sub_rev] at h₃
    exact (norm_sub_le_norm_sub_add_norm_sub _ (P.full.u (o t)) _).trans
      ((add_le_add h₁ h₃).trans_eq (by ring))
  have h₃ := hd.2
  rw [norm_sub_rev] at h₃
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P.full.v (o t)) _).trans
    ((add_le_add h₂ h₃).trans_eq (by ring))

lemma StartData.before (q : StartData P δ K Y L T o) (h₀ : Switch P δ K) (hk : 0 < K)
    (ht : t ∈ Icc (joinAt P δ) T) (ht' : t ≤ P.stop) :
    atDistance p 0 P.run P.full t ((32*Y*K+K)*(σ/e)) := by
  have hh : e*|t-joinAt P δ| ≤ 16*K*σ := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 le_rfl) P.param.1.le).trans q.elapsed
  have h₁ := q.finite.both P.unit ⟨ht.1,(le_min_iff.mp ht').1⟩
    (left_mem_Icc.mpr q.finite.time.le) hh
  have h₂ := q.full.both P.unit ⟨ht.1,(le_min_iff.mp ht').2⟩
    (left_mem_Icc.mpr q.full.time.le) hh
  have hs := (h₀.past.mono (mul_le_mul_of_nonneg_left (scale_shift P).2 hk.le)).now h₀.since
  exact field_dist.mpr ⟨(triangle h₁.1 hs.1 h₂.1).trans_eq (by ring),
    (triangle h₁.2 hs.2 h₂.2).trans_eq (by ring)⟩

end FoldExit.Alignment
