module

public import Solution.Alignment.MonotoneArc

public section

/-! # Advancing to a common mean at controlled physical and slow time cost -/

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

lemma Arc.displacement (a : Arc p B n e r s δ Y)
    {s' : ℝ} (hs : s ≤ s') (ht : t ≤ r.t) (hle : s' ≤ t) :
    ‖r.u t-r.u s'‖ ≤ Y*(t-s') ∧ ‖r.v t-r.v s'‖ ≤ Y*(e*(t-s')) := by
  have hi := Icc_subset_Icc hs ht
  have hy := zero_le_one.trans a.one
  rw [← mul_assoc]
  constructor
  · refine left_estimate hle hy (a.fast.mono hi) ?_
    intro x hx
    obtain ⟨v⟩ := a.velocity _ (hi (Ioo_subset_Icc_self hx))
    exact ⟨_,v.fast,v.size⟩
  refine left_estimate hle (mul_nonneg hy a.eps.le) (a.slow.mono hi) ?_
  intro x hx
  obtain ⟨v⟩ := a.velocity _ (hi (Ioo_subset_Icc_self hx))
  refine ⟨_,v.slow,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos a.eps,mul_comm]
  exact mul_le_mul_of_nonneg_right v.bound a.eps.le

lemma Arc.range (a : Arc p B n e r s δ Y) (ht : T ∈ Icc (mean r s) B.ρ) :
    ∃ t ∈ Icc s r.t, mean r t = T :=
  intermediate_value_Icc a.time.le a.cont ⟨ht.1,ht.2.trans_eq a.hit.symm⟩

lemma Arc.advance (a : Arc p B n e r s δ Y) (ht : T ∈ Icc (mean r s) B.ρ)
    (hg : T-mean r s ≤ K*(σ/η e))
    (hb : 16*K*σ ≤ δ/8*η e^2) :
    ∃ t ∈ Icc s r.t, mean r t = T ∧ δ/8 ≤ η e*(r.t-t) ∧ e*(t-s) ≤ 16*K*σ ∧
      ‖r.u t-r.u s‖ ≤ 2*K*(σ/η e) ∧ ‖r.v t-r.v s‖ ≤ Y*(16*K*σ) := by
  obtain ⟨t,hy,he⟩ := a.range ht
  have hp := eta_positive a.eps
  have hh := (a.gain le_rfl hy.2 hy.1).trans (he.symm ▸ hg)
  have h₁ : e*(t-s) ≤ 16*K*σ := by
    rw [← mul_div_assoc,le_div_iff₀ hp] at hh
    linarith only [hh,congrArg (fun z => z*(t-s)) (eta_cube a.eps)]
  have h₂ : η e*(t-s) ≤ δ/8 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    linarith only [h₁,hb,congrArg (fun z => z*(t-s)) (eta_cube a.eps)]
  refine ⟨t,hy,he,?_,h₁,?_,?_⟩
  · linarith only [h₂,a.duration.1]
  · have hu := a.move hy
    rw [he] at hu
    linarith only [hu,hg]
  exact (a.displacement le_rfl hy.2 hy.1).2.trans
    (mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans a.one))

end FoldExit.Alignment
