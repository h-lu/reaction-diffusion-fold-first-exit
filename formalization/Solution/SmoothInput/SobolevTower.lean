module

public import Solution.Sampling.SeparatedSeed

@[expose] public section

/-! # A closed realization of smooth fixed-mean data -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.SmoothInput
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate
open FoldExit.Inner hiding amplitude
open FoldExit.Regularity FoldExit.Smoothing FoldExit.ReducedError
variable {p : Model} {B : Box} {m : Family} {x y : Input} {u v w : X}
  {i j k l n d H : ℕ} {fast : Bool} {α r δ a t s c C K E b θ ε : ℝ}
  {N φ : ℕ → ℕ} {e g : ℕ → ℝ}
  {ip : IncomingParams p} {I : Leakage.Branch} {h : Setup ip B m E b θ I}
open FoldExit.Sensitivity FoldExit.Sampling FoldExit.Separation
variable {W : Domain ip B m} {J : Upper.Context h} {lam : Option ℝ} {hl : 0 < p.L}
  {z z' : ℕ → X} {uₙ : ℕ → X} {T M E' σ : ℝ} {R : ℕ → X → ℝ → Exit}

abbrev Tower := ℕ → X

def space (p : Model) (b : ℝ) : Set Tower :=
  {z | avg (z 0) = b ∧ ∀ k j, z k j = Real.sqrt (q p j ^ k) * z 0 j}

lemma space_closed (p : Model) (b : ℝ) : IsClosed (space p b) := by
  have hm : IsClosed {z : Tower | avg (z 0) = b} :=
    isClosed_eq (avgCLM.continuous.comp (continuous_apply 0)) continuous_const
  change IsClosed ({z : Tower | avg (z 0) = b} ∩
    {z : Tower | ∀ k j, z k j = Real.sqrt (q p j ^ k) * z 0 j})
  apply hm.inter
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun k => isClosed_iInter fun j => ?_
  exact isClosed_eq ((coordCLM j).continuous.comp (continuous_apply k))
    (continuous_const.mul ((coordCLM j).continuous.comp (continuous_apply 0)))

lemma space_summable (hz : z ∈ space p b) : smooth p (z 0) := by
  intro k
  refine (summable_sq (z k)).congr fun j => ?_
  rw [hz.2 k j,mul_pow,Real.sq_sqrt (pow_nonneg (q_pos _ _).le _)]

lemma smooth_down (hh : 1 ≤ p.h) (hu : smooth p u) : smooth p (down p u) := by
  intro k
  apply Summable.of_nonneg_of_le _ _ (hu k)
  · intro j
    exact mul_nonneg (pow_nonneg (q_pos p j).le _) (sq_nonneg _)
  intro j
  rw [down_mode hh,mul_pow]
  have hj : tail p j 1 ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (q_ge_one p j)
    have h : (1:ℝ) ≤ p.h := by exact_mod_cast hh
    push_cast
    linarith
  have ht := Estimate.tail_pos p j 1
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ ht.le hj)) (pow_nonneg (q_pos _ _).le _)

lemma projected (hz : z ∈ space p b) (n : ℕ) :
    (fun k => proj n (z k)) ∈ space p b := by
  refine ⟨(avg_project _ _).trans hz.1,?_⟩
  intro k j
  dsimp only
  rw [proj_apply,proj_apply]
  split
  · exact hz.2 _ _
  rw [mul_zero]


lemma polynomial_near (hz : z ∈ space p b) (a : ℝ) {P : Set Tower} (hp : P ∈ 𝓝 z) :
    ∃ y ∈ P, y ∈ space p b ∧ finiteInput (flat a,y 0) := by
  have ht : Tendsto (fun n k => proj n (z k)) atTop (𝓝 z) :=
    tendsto_pi_nhds.mpr fun k => tendsto_proj (z k)
  obtain ⟨n,hn,hy⟩ := ((eventually_gt_atTop 0).and (ht.eventually (eventually_mem_set.mpr hp))).exists
  refine ⟨_,hy,projected hz n,n,?_⟩
  intro j hj
  simp [flat_apply,proj_apply,hn.ne',(hn.trans_le hj).ne',not_lt.mpr hj]

end FoldExit.SmoothInput
