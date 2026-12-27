module

public import Solution.Incoming.PoleContinuity

@[expose] public section

/-! # The uniform finite-part remainder in the original spatial norm -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {E M : ℝ}
    {n : ℕ} {x : Input} {y P : ℝ → X} {pStar : X} {θ a : ℝ}

def finiteFactor (H : LayerBox ip B m E) (A : OperatorWindow ip) (M : ℝ) :=
  let I := memoryBound ip B.b B.ρ
  let L := regularFactor A H.J B.b M I
  let C := psiSize A M
  startFactor A B.b I/(B.b/2) + (2*L+C) + 6*(L+C)

lemma regularFactor_nonneg (A : OperatorWindow ip) (J : LagRates) (b : ℝ)
    {I : ℝ} (hM : 0 < M) (hi : 0 ≤ I) : 0 ≤ regularFactor A J b M I := by
  have := poleFactor_nonneg A J hM
  have := A.hG
  have := A.linear_pos
  unfold regularFactor growthFactor startFactor
  positivity

lemma FirstCorrection.regular_rate (h : FirstCorrection ip m n x y P pStar)
    (H : LayerBox ip B m E) (A : OperatorWindow ip) (hh : 1 ≤ p.h) (hx : x ∈ ball p B)
    (u : UniformPath ip B.b M) (ht : θ ∈ Ico (B.b/4) (contact p n m x).T) :
    let z := contact p n m x
    let q := contactResidue p n (m.graph n) z
    ‖regularized z.T q P θ-pStar‖ ≤ finiteFactor H A M*Real.sqrt (z.T-θ)*logWeight (z.T-θ) := by
  intro z q
  have hb := H.window.hb
  have hr := H.window.entry n x hx (E/2) ⟨half_pos H.window.hE,half_lt_self H.window.hE⟩
  have hc := H.window.charts n
  rw [H.window.graph] at hc
  have hI := h.memory_bound H hh hx
  have he := h.equation
  have h₀ := hr.red.start_bound hc A hb hI he
  have h₁ := u.regular_bound A hr.red hc hr.tube hb hr.time hI he
  have hl : Tendsto (fun d => P (z.T-d) - Real.log d • q) (𝓝[>] 0) (𝓝 pStar) := by
    simpa only [q,contactResidue,smul_smul,div_eq_mul_inv] using h.limit
  have hq : ∀ t, 0 ≤ t → ‖heat p t q - q‖ ≤ Real.sqrt t * psiSize A M := by
    unfold q
    rw [H.window.graph]
    exact fun _ h₄ => hr.red.heat_residue hc A (u.terminal hr.red hb.1) hr.tube.k h₄
  have h₂ := div_nonneg hb.1.le (by norm_num : (0:ℝ) ≤ 4)
  have h₃ : B.b/2 ≤ z.T - B.b/4 := by linarith only [hr.red.lo]
  have h₄ := div_le_div_of_nonneg_left ((norm_nonneg _).trans h₀) (half_pos hb.1) h₃
  have h₅ := regularFactor_nonneg A H.J B.b u.pos ((norm_nonneg _).trans hI)
  have h₆ : 0 ≤ psiSize A M := Real.sqrt_nonneg _
  unfold q at hl hq ⊢
  rw [H.window.graph] at hl hq ⊢
  have h₇ := finite_part_rate h₂ ht.1 ht.2 ((sub_le_self _ h₂).trans hr.time)
    h₆ h₅ h₀ he hq h₁ hl
  exact h₇.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add (add_le_add h₄ le_rfl) le_rfl)
      (Real.sqrt_nonneg _)) (logWeight_pos _).le)

end FoldExit.Incoming
