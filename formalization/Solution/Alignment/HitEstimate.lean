module

public import Solution.Alignment.AlignedStart

@[expose] public section

/-! # Triple error at the two actual stopping times -/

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

def hitCost (p : Model) (K Y L δ : ℝ) :=
  3*finalBound (μ p 1/2) (energyCost L Y) (initialCost K Y) δ

lemma hitCost_pos (hL : 0 < p.L) (hk : 0 < K) (hy : 1 ≤ Y) (hl : 1 ≤ L) (hd : 0 < δ) :
    0 < hitCost p K Y L δ :=
  mul_pos (by norm_num) (final_bound_pos (half_pos (mu_pos hL one_pos))
    (energy_cost hl hy).1 (initial_pos hk Y) hd)

lemma StartData.weights (q : StartData P δ K Y L T o) (hk : 0 < K) :
    PositiveWeight (μ p 1/2) (energyCost L Y) (initialCost K Y) e σ :=
  ⟨half_pos (mu_pos ip.rp.fc.fb.hL one_pos),(energy_cost q.one q.finite.one).1,
    initial_pos hk Y,P.param.1,P.pos⟩

lemma StartData.hit (q : StartData P δ K Y L T o) (hk : 0 < K) (hd : 0 < δ) :
    size (actual P.n m e P.x-actual 0 m e P.x) ≤ hitCost p K Y L δ*σ := by
  obtain ⟨hu,hv,ht⟩ := q.dynamics.endpoint ip.rp.fc.fb.hL (q.weights hk)
    q.fast q.slow q.cost hd q.duration
  rw [matchedU,q.clock.last] at hu
  rw [matchedV,q.clock.last] at hv
  rw [timeGap,q.clock.last,mul_sub] at ht
  change |e*P.run.t-e*P.full.t| + ‖P.run.v P.run.t-P.full.v P.full.t‖ +
    ‖P.run.u P.run.t-P.full.u P.full.t‖ ≤ _
  unfold hitCost
  linarith only [hu,hv,ht]

def midCost (p : Model) (K Y L : ℝ) :=
  let H := energyCost L Y
  let A := initialCost K Y
  let γ := μ p 1/2
  A+(2*H/γ+1)*weightBound γ H A

lemma weightBound_pos (hg : 0 < γ) (hk : 1 ≤ K) (ha : 0 < A₀) :
    0 < weightBound γ K A₀ := by
  have := zero_lt_one.trans_le hk
  unfold weightBound transientCost
  positivity

lemma midCost_spec (hL : 0 < p.L) (hk : 0 < K) (hy : 1 ≤ Y) (hl : 1 ≤ L) :
    weightBound (μ p 1/2) (energyCost L Y) (initialCost K Y) ≤ midCost p K Y L := by
  have hg := half_pos (mu_pos hL one_pos)
  have h₀ := (energy_cost hl hy).1
  have ha := initial_pos hk Y
  have := zero_lt_one.trans_le h₀
  exact le_add_of_nonneg_of_le ha.le (le_mul_of_one_le_left
    (weightBound_pos hg h₀ ha).le (le_add_of_nonneg_left (by positivity)))

lemma midCost_pos (hL : 0 < p.L) (hk : 0 < K) (hy : 1 ≤ Y) (hl : 1 ≤ L) :
    0 < midCost p K Y L :=
  (weightBound_pos (half_pos (mu_pos hL one_pos)) (energy_cost hl hy).1
    (initial_pos hk Y)).trans_le (midCost_spec hL hk hy hl)

end FoldExit.Alignment
