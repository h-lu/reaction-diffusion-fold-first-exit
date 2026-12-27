module

public import Solution.Accuracy.PowerTest

@[expose] public section

/-! # The Neumann weight and a single rank product for arbitrary real exponent -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Accuracy
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
variable {p : Model} {B : Box} {m : Family} {o : Obs} {d i j k n : ℕ}
    {C c E ε s t : ℝ} {a b e τ : ℕ → ℝ} {N : ℕ → ℕ}
    {f g : ℕ → Input → ℝ} {K : Set Input} {x : Input}
variable {P P' : ℕ → ℝ} {L γ α : ℝ}

def factor (n k : ℕ) (γ ε : ℝ) := (n:ℝ) * ε^(γ/(2*(k:ℝ)))
def quotient (p : Model) (n k : ℕ) (γ ε : ℝ) := 1/(q p n^k*ε^γ)

lemma rank_weight (hL : 0 < p.L) (hn : 0 < n) :
    1/q p 1 ≤ (n:ℝ)^2/q p n ∧ (n:ℝ)^2/q p n ≤ 1/μ p 1 := by
  have he : q p n = 1+(n:ℝ)^2*μ p 1 := by
    simp only [q,μ,Nat.cast_one]
    ring
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (q_pos p 1) (q_pos p n),div_le_div_iff₀ (q_pos p n) (mu_pos hL one_pos),
    he,q]
  constructor <;> linarith only [one_le_pow₀ ht (n:=2)]

lemma rank_identity (hε : 0 < ε) (hk : 0 < k) (p : Model) (n : ℕ) (γ : ℝ) :
    quotient p n k γ ε * factor n k γ ε^(2*k) = ((n:ℝ)^2/q p n)^k := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hq := q_pos p n
  have hv := Real.rpow_pos_of_pos hε γ
  rw [quotient,factor,mul_pow,← Real.rpow_mul_natCast hε.le,
    show γ/(2*(k:ℝ))*((2*k:ℕ):ℝ)=γ by push_cast; field_simp,
    div_pow,← pow_mul]
  field_simp

lemma rank_test (hL : 0 < p.L) (hk : 0 < k) (hn : Tendsto N atTop atTop)
    (he : Tendsto e atTop (𝓝[>] 0)) (γ : ℝ) :
    PowerTest (fun i => factor (N i) k γ (e i)) (fun i => quotient p (N i) k γ (e i)) (2*k)
      ((1/q p 1)^k) ((1/μ p 1)^k) := by
  have hq := q_pos p 1
  have hm := mu_pos hL one_pos
  refine ⟨by omega,by positivity,by positivity,?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0),he.eventually self_mem_nhdsWithin]
    with i hi hi'
  have hε : 0 < e i := hi'
  have hq' := q_pos p (N i)
  rw [rank_identity hε hk]
  have hb := rank_weight hL hi
  exact ⟨by unfold factor; positivity,by unfold quotient; positivity,
    pow_le_pow_left₀ (by positivity) hb.1 _,pow_le_pow_left₀ (by positivity) hb.2 _⟩

end FoldExit.Accuracy
