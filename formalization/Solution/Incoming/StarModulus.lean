module

public import Solution.Incoming.StarHeat

@[expose] public section

/-! # Uniform semigroup modulus at the finite part -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {E M : ℝ}
    {n : ℕ} {x : Input} {y P : ℝ → X} {pStar : X} {θ a : ℝ}
    {L e d : ℝ}

def starModulus (H : LayerBox ip B m E) (A : OperatorWindow ip) (M : ℝ) :=
  let I := memoryBound ip B.b B.ρ
  let L := regularFactor A H.J B.b M I
  let B₀ := psiSize A M
  finiteFactor H A M + B₀ + 6*(L+B₀)

theorem FirstCorrection.star_heat (h : FirstCorrection ip m n x y P pStar)
    (H : LayerBox ip B m E) (A : OperatorWindow ip) (hh : 1 ≤ p.h)
    (hx : x ∈ ball p B) (u : UniformPath ip B.b M) (hd : d ∈ Ioc (0:ℝ) (B.b/2)) :
    ‖heat p d pStar-pStar‖ ≤ starModulus H A M * Real.sqrt d * logWeight d := by
  let z := contact p n m x
  let g := buildChart ip.rp.fc n
  have hb := H.window.hb
  have hr := H.window.entry n x hx (E/2) ⟨half_pos H.window.hE,half_lt_self H.window.hE⟩
  have hc := H.window.charts n
  rw [H.window.graph] at hc
  have hI := h.memory_bound H hh hx
  have hs : B.b/4 ≤ z.T-d := by linarith only [hd.2,hr.red.lo]
  have hs' : 0 ≤ z.T-d := (by linarith only [hb.1] : 0 ≤ B.b/4).trans hs
  have ht := sub_lt_self z.T hd.1
  have h₁ := h.regular_rate H A hh hx u (θ := z.T-d) ⟨hs,ht⟩
  dsimp only at h₁
  rw [H.window.graph] at h₁
  have hl : Tendsto (fun r => P (z.T-r) - Real.log r • contactResidue p n g z)
      (𝓝[>] 0) (𝓝 pStar) := by
    have hw := h.limit
    dsimp only at hw
    rw [H.window.graph] at hw
    simpa only [g,contactResidue,smul_smul,div_eq_mul_inv] using hw
  have hq := fun (t : ℝ) (ht : 0 ≤ t) =>
    hr.red.heat_residue hc A (u.terminal hr.red hb.1) hr.tube.k ht
  have h₂ := finite_part_step hs' ht ((sub_le_self _ hs').trans hr.time)
    (show 0 ≤ psiSize A M from Real.sqrt_nonneg _)
    (regularFactor_nonneg A H.J B.b u.pos ((norm_nonneg _).trans hI)) h.equation hq
    (fun x hx' => u.regular_bound A hr.red hc hr.tube hb hr.time hI h.equation x
      ⟨hs.trans hx'.1,hx'.2⟩) hl
  have h₃ := finite_part_heat ht.le (hq _ (sub_nonneg.mpr ht.le)) h₁ h₂
  rw [sub_sub_cancel] at h₃
  exact h₃

end FoldExit.Incoming
