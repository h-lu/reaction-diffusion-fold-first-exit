module

public import Solution.Analytic.HeatTerms

public section

/-! # An exponential bound at every positive rank -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
variable {Y Y' W : ℝ × X} {F₀ : ℝ × X → ℝ} {ρ : ℝ}
open FoldExit.CoeffError
open FoldExit.AiryAsymp
variable {E' : ℝ} {f : ℕ → Input → Exit}

lemma rank_mono (hr : 0 ≤ r) (hn : n ≤ N) : decay r N ≤ decay r n :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast hn) (neg_nonpos.mpr hr))

theorem Window.exponential (W : Window h) (hr : r ≤ min B.r b) (hd : δ ≤ min B.δ b)
    (he : expansion p ⟨B.b,B.ρ,r,δ⟩ m standardAiry f E') :
    Upper.exponential p ⟨B.b,B.ρ,r,δ⟩ m f := by
  obtain ⟨N,K,hK,hu⟩ := W.distance
  let H : Rates h N := ⟨W,K,hK,hu⟩
  obtain ⟨L,hL,hf⟩ := H.leading_terms standardAiry
  obtain ⟨C,hC,hc⟩ := Estimate.expansion_bound he
  have ht := exponent_pos h
  let M := 2*C/decay (exponent p B) N
  have hm : 0 < M := div_pos (by positivity) (decay_pos _ _)
  refine ⟨exponent p B,ht,max L M,hL.trans_le (le_max_left _ _),?_⟩
  intro n hn x hx
  have hp := (decay_pos (exponent p B) n).le
  rcases le_total N n with hi|hi
  · have hy := subball (B := B) (le_min_iff.mp hr).1 (le_min_iff.mp hd).1 hx
    have hz : LocalFlow.tiny p B.b b x :=
      ⟨hx.2.1.trans (le_min_iff.mp hr).2,hx.2.2.trans (le_min_iff.mp hd).2⟩
    exact (hf ⟨n,x,hi,hy,hz⟩ f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  refine (crude_leading (hc n x hx).1 (hc 0 x hx).1).trans ?_
  change 2*C ≤ max L M*decay (exponent p B) n
  apply (div_le_iff₀ (decay_pos _ _)).mp
  exact (div_le_div_of_nonneg_left (by positivity) (decay_pos _ _) (rank_mono ht.le hi)).trans
    (le_max_right _ _)

theorem Window.compare (W : Window h) :
    ∃ r > (0:ℝ), ∃ δ > (0:ℝ), ∃ E' ∈ Ioo (0:ℝ) 1,
      ∀ r' ∈ Ioc 0 r, ∀ δ' ∈ Ioc 0 δ, comparison p ⟨B.b,B.ρ,r',δ'⟩ E' := by
  obtain ⟨E',he,f,hf⟩ := W.ctx.affine W.affine
  refine ⟨min B.r b,lt_min W.ctx.fast h.near.pos,min B.δ b,lt_min W.ctx.slow h.near.pos,
    E',⟨he.1,he.2.trans_lt W.ctx.unit⟩,?_⟩
  intro r hr δ hd
  obtain ⟨hs,hp⟩ := hf r hr.2 δ hd.2
  exact hs.affine hp (W.ctx.idx.trans W.affine) W.ctx.reg fun _ =>
    W.exponential hr.2 hd.2 hs.asymptotic

end FoldExit.Analytic
