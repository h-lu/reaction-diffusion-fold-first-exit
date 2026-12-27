module

public import Solution.CoeffError.LeadingRates

@[expose] public section

/-! # Actual paths with an entrance tail estimate at a common rank -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Transport
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}

structure Paths (h : Setup ip B m E b θ I) (l : ℕ) (e σ : ℝ) extends Sample h l where
  param : e ∈ Ioo 0 E
  before : e < h.d₀
  unit : e ≤ 1
  cost : amplitude p n l e I C ≤ σ

abbrev Paths.run (P : Paths h l e σ) := m.run P.n e P.x
abbrev Paths.full (P : Paths h l e σ) := m.run 0 e P.x
abbrev Paths.stop (P : Paths h l e σ) := min P.run.t P.full.t

lemma Paths.pos (P : Paths h l e σ) : 0 < σ :=
  (amplitude_pos P.nn p P.n l P.param.1 I).trans_le P.cost

lemma Paths.floor (P : Paths h l e σ) : 1/q p P.n^l ≤ σ := by
  simpa using (amplitude_tail P.nn p P.n l P.param.1 I zero_le_one).trans
    (mul_le_mul_of_nonneg_left P.cost zero_le_one)

lemma Paths.reduced (P : Paths h l e σ) : P.scale ≤ σ := by
  apply le_trans _ P.cost
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ P.nn
  unfold Leakage.entryRate
  have he := P.param.1
  have hq := q_pos p P.n
  split
  · simp only [resolution,zero_div,add_zero]
    exact le_add_of_nonneg_right (by positivity)
  rw [zero_div]
  positivity

lemma Paths.first (P : Paths h l e σ) :
    Entry h.S h.J h.q₀ P.n e P.x P.z P.run := h.H.entry P.n P.x P.member.2 e P.param

lemma Paths.second (P : Paths h l e σ) :
    Entry h.S h.J h.q₀ 0 e P.x P.z' P.full := h.H.entry 0 P.x P.member.2 e P.param

lemma Paths.close (P : Paths h l e σ) : LocalFlow.tiny p B.b h.d₀ P.x :=
  ⟨P.near.1.trans h.shrink,P.near.2.trans h.shrink⟩

lemma Paths.tail_bound (P : Paths h l e σ) (hc : 0 ≤ C) :
    C/q p P.n^l ≤ C*σ := by
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left P.floor hc

lemma Paths.tail_square (P : Paths h l e σ) (hc : 0 ≤ C) :
    C/q p P.n^(2*l) ≤ C*σ^2 := by
  rw [← mul_one_div,mul_comm 2,pow_mul,one_div,← inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := q_pos p P.n; positivity)
    (by rw [← one_div]; exact P.floor) _) hc

lemma interval_start (h : Setup ip B m E b θ I) (l : ℕ) :
    ∃ K > (0:ℝ), ∀ {e σ : ℝ} (P : Paths h l e σ),
      θ/e ≤ P.stop ∧ ∀ t ∈ Icc (7*(θ/e)/8) (θ/e),
        atDistance p 0 P.run P.full t (K*σ) := by
  obtain ⟨K,hK,hb⟩ := entrance_ambient h.W h.H h.hh h.smooth h.width l
  refine ⟨K,hK,?_⟩
  intro e σ P
  obtain ⟨ht,hd⟩ := hb P.large P.nn P.tail P.x P.member P.close e P.param P.before P.unit
  exact ⟨ht,fun t ht => (hd t ht).mono (mul_le_mul_of_nonneg_left P.cost hK.le)⟩

end FoldExit.Transport
