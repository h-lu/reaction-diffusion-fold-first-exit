module

public import Solution.SmoothInput.BackgroundFlow

public section

/-! # Rank decay to every order on a common positive interval -/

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
variable {U : Set X} {F : ℕ → X → ℝ → Exit}
variable {A : Airy} {D : ℕ → Input → Exit} {Y : ℝ} {r₁ r₂ : Run}
variable {H₀ : ℕ} {P : ℝ → Exit}
open FoldExit.Tails
variable {Z : Contact} {n₀ : ℕ}
open FoldExit.Accuracy
variable {B₁ : LagBall ip} {S : StripData ip B₁ B.b} {J₁ : LagRates} {q₀ : ℝ} {Z' : Contact}

lemma power_limit (hl : 0 < p.L) (hl' : 0 < l) (C : ℝ) :
    Tendsto (fun n => C/FoldExit.q p n^l) atTop (𝓝 0) := by
  have hq : Tendsto (q p) atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_left zero_le_one) (Curvature.frequency_limit hl)
  exact ((tendsto_pow_atTop hl'.ne').comp hq).const_div_atTop C

lemma positive_background (J : Upper.Context h) (q : Interval h E')
    (hx : x ∈ ball p B) (hu : regularData p x) (hs : 0 < s) (hl : 0 < l) :
    ∃ M > (0:ℝ), ∀ᶠ n in atTop, ∀ ε ∈ Ioo 0 E', s ≤ ε →
      ‖actual 0 m ε x-actual n m ε x‖ ≤ M/FoldExit.q p n^l := by
  obtain ⟨C,hc,hb⟩ := all_orders h hx hu 0 l
  obtain ⟨Y,hy,hd⟩ := q.control
  let K := Real.exp (lipschitz ip 1 * (2*B.b/s))
  have hk : 0 < K := Real.exp_pos _
  let L := K*(2*C)
  have hp := rise_pos h.H.hρ
  have ht := power_limit ip.rp.fc.fb.hL hl L
  refine ⟨L+(1+Y)*(L/rise B.ρ),by unfold L; positivity,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hp)] with n hn ε he hε
  have hv := q.param he
  have he₁ := (hv.2.trans J.unit).le
  have hg := rank_flow (h.H.entry n x hx ε hv) (h.H.entry 0 x hx ε hv) he₁
    (fun t ht => hb 0 ε hv t ht n)
    (right_mem_Icc.mpr (le_min (h.H.entry n x hx ε hv).stopped.pos.le
      (h.H.entry 0 x hx ε hv).stopped.pos.le))
  have hh := hg.trans (mul_le_mul_of_nonneg_right (amplifies ip h.H.hb.1 hs hε he₁)
    (by have := q_pos p n; positivity))
  rw [← mul_div_assoc 2 C,← mul_div_assoc (Real.exp _) (2*C)] at hh
  exact (rank_end J hv hy (hd _ he) hx hh hn).trans_eq (by unfold L K; ring)

theorem rapid_background (J : Upper.Context h) (q : Interval h E')
    (hx : x ∈ ball p B) (hu : regularData p x) (ht : LocalFlow.tiny p B.b b x) :
    rapidBackground p m E' x := by
  intro l
  obtain ⟨C,hc,s,hs,hb⟩ := singular_background J hx hu ht (l+1)
  obtain ⟨K,hk,hg⟩ := positive_background J q hx hu hs (Nat.succ_pos l)
  refine ⟨max C K,hc.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hb,hg] with n hn hp ε he
  have hq := q_pos p n
  have h₁ : ‖actual 0 m ε x-actual n m ε x‖ ≤ max C K/FoldExit.q p n^(l+1) := by
    rcases lt_or_ge ε s with ha|ha
    · exact (hn ε ⟨he.1,ha⟩).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    exact (hp ε he ha).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  exact h₁.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (q_ge_one p n) (Nat.le_succ l)))

end FoldExit.SmoothInput
