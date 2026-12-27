module

public import Solution.Inner.AiryLag

@[expose] public section

/-! # The initial scaled mean on the same stopped run as the field match -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp

def scaledMean (g : Chart) (z : Contact) (r : Run) (e s : ℝ) :=
  (avg (r.u (fastTime z e s))-critical g z)/η e

def meanCost {b : ℝ} (S : StripData ip D b) (J : LagRates) (ρ : ℝ) :=
  let C := lagConstants ip D J S.hI.le S.hY.le
  2*lagLeading C b + Real.sqrt (12/5*(1+2*ip.rp.fc.fb.C_z)) *
    Real.sqrt (60*trackBound S C ρ) + J.B + 3

lemma mean_overlap (h : Scale e a) (hr : Entry S J q₀ n e x z r)
    (u : UniformPath ip B.b M) (hd : a^60 ≤ B.b/2)
    (ht : trackingCut S J B.ρ * a^4 ≤ 1) :
    let g := buildChart ip.rp.fc n
    let s := -length a
    fastTime z e s ∈ Icc 0 r.t ∧
    |scaledMean g z r e s - W p n g z standardAiry s| ≤ meanCost S J B.ρ * a^10 := by
  intro g s
  let C := lagConstants ip D J S.hI.le S.hY.le
  let θ := z.T-a^60
  have hx : θ ∈ Icc (B.b/4) (z.T-trackingCut S J B.ρ*η e^2) :=
    ⟨by unfold θ; linarith only [hd,hr.red.lo],sub_le_sub_left (h.match_distance ht).1 _⟩
  have hx₀ : 0 ≤ θ := by linarith only [hx.1,hr.hb.1]
  have hx₁ : θ ≤ z.T := sub_le_self _ (pow_nonneg h.pos.le _)
  have hθ : z.T-θ = a^60 := sub_sub_cancel _ _
  have ht' : fastTime z e s = θ/e := by rw [fastTime,show slowTime z e s = θ from h.gap z]
  obtain ⟨h₁,h₂,_,_,h₃⟩ := hr.tracking C le_rfl (θ := θ) ⟨hx₀,hx.2⟩
  refine ⟨ht'.symm ▸ (show θ/e ∈ Icc 0 r.t from ⟨div_nonneg hx₀ h.eps.le,h₁⟩),?_⟩
  have h₄ := hr.leading C le_rfl (t := θ/e) (by rw [mul_div_cancel₀ _ h.eps.ne']; exact hx)
  dsimp only at h₃ h₄
  rw [hθ] at h₃
  rw [mul_div_cancel₀ _ h.eps.ne',hθ] at h₄
  have h₅ := low_holder_half ip.rp.fc n h₂ (hr.red.red.2.2.1 θ ⟨hx₀,hx₁⟩)
  have h₆ := hr.red.root_expansion hr.tube hr.hb.1 hr.time (θ := θ) ⟨hx.1,hx₁⟩
  dsimp only [rootSlope] at h₆
  rw [hθ] at h₆
  have hk : 1/4 ≤ κ p n g z := by unfold g; linarith only [hr.tube.k]
  have hν := (u.near hr.red).1.1
  rw [scaledMean,ht']
  refine h.mean_cost (k := κ p n g z) (ν₀ := ν p n g z)
    (y := g.low (r.v (θ/e))) (v := g.low (z.path θ)) (A := 2*lagLeading C B.b)
    (R := J.B) hk hν ?_ ?_ ?_ rfl
  · exact h₄.trans ((mul_le_mul_of_nonneg_left h.leading_cost
      (lagLeading_pos C hr.hb.1).le).trans_eq (by ring))
  · have hh := (Real.sqrt_le_sqrt h₃).trans (h.sqrt_cost (trackBound_pos S C B.ρ).le)
    exact h₅.trans ((mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm)
  exact h₆.trans (mul_le_mul_of_nonneg_left (h.order (by decide : 42 ≤ 60)) J.hB.le)

end FoldExit.Inner
