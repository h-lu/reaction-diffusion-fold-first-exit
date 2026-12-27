module

public import Solution.ReducedError.FoldPatch

public section

/-! # Test the two minimum points against each other at the same fluctuation -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ReducedError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner hiding amplitude
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}
open FoldExit.Dual
variable {F G H U₁ V₁ F₁ G₁ : ℝ → ℝ} {σ τ η₀ : ℝ}
open FoldExit.Convolution
variable {P : ℝ × ℝ → Prop} {B₁ B₂ A₁ A₂ : ℝ}
variable {i₁ i₂ : Kind}
variable {I : Branch}
open FoldExit.Leakage
open FoldExit.Recovery
variable {z' : Contact} {g₀ : Chart}
variable {gp : GraphParams p} {fc : FoldChartParams p} {n' : ℕ} {a' : ℝ}

lemma Patch.test (h : Patch ip D δ L) (hR : Region ip R) (hA : 0 ≤ A) (l : ℕ) :
    ∃ K > (0:ℝ), ∀ {N n n' : ℕ} {w : X},
      opposite N n n' → proj n w = w → proj n' w = w → avg w = 0 → ‖w‖ < δ →
      Sob p (2*l) w A →
      let g := buildChart ip.rp.fc n
      let g' := buildChart ip.rp.fc n'
      minimum ip.rp.fc n' w + 5/12*(g.fold w-g'.fold w)^2 ≤
        minimum ip.rp.fc n w + K/q p N^l := by
  obtain ⟨C,hc,hb⟩ := equilibrium_tail hR (add_nonneg D.hR.le hA) l
  refine ⟨4*C,by positivity,?_⟩
  intro N n n' w ho hp hp' hz hw hs g g'
  have he := h.equil hp hz hw
  have hf := fold_average hz ip.rp.fc n
  have hm : |minimum ip.rp.fc n w| ≤ D.R := by
    rw [← hf.1]
    exact (Observation.mean_le _).trans (h.curve n hw).2.le
  have hu := sob_add ((sob_flat p (2*l) (minimum ip.rp.fc n w)).mono hm) hs
  have hy := he.vertical hp' hz (hw.trans_le h.small) (hb ho he hu)
  rw [hf.1,hf.2,sub_self,norm_zero,mul_zero,zero_add] at hy
  have hq := (chart_hgt_quad ip.rp.fc n' he.coord.le (hw.trans_le h.small)).1
  rw [mul_div_assoc]
  simp only [minimum] at hy ⊢
  unfold g g'
  linarith only [(abs_le.mp hy).1,hq]

lemma Patch.minima (h : Patch ip D δ L) (hR : Region ip R) (hA : 0 ≤ A) (l : ℕ) :
    ∃ K > (0:ℝ), ∀ {n : ℕ} {w : X}, proj n w = w → avg w = 0 → ‖w‖ < δ →
      Sob p (2*(l*2)) w A →
      |minimum ip.rp.fc n w - minimum ip.rp.fc 0 w| ≤ K/q p n^l ∧
      |(buildChart ip.rp.fc n).fold w - (buildChart ip.rp.fc 0).fold w| ≤ K/q p n^l := by
  obtain ⟨M,hm,hb⟩ := h.test hR hA (l*2)
  let K := M + Real.sqrt (3*M)
  refine ⟨K,by unfold K; positivity,?_⟩
  intro n w hp hz hw hs
  have h₁ := hb (show opposite n n 0 from Or.inl ⟨rfl,rfl⟩) hp (proj_zero w) hz hw hs
  have h₂ := hb (show opposite n 0 n from Or.inr ⟨rfl,rfl⟩) (proj_zero w) hp hz hw hs
  let a := (buildChart ip.rp.fc n).fold w
  let b := (buildChart ip.rp.fc 0).fold w
  have hq := pow_pos (q_pos p n) l
  have hM : M/q p n^(l*2) ≤ K/q p n^l :=
    div_le_div₀ (by unfold K; positivity) (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hq
      (pow_le_pow_right₀ (q_ge_one _ _) (by omega))
  dsimp only at h₁ h₂
  constructor
  · apply abs_le.mpr
    have hsq := sq_nonneg (a-b)
    unfold a b at hsq
    constructor <;> linarith only [h₁,h₂,hM,hsq]
  have hx : (a-b)^2 ≤ 3*M/q p n^(l*2) := by
    unfold a b
    rw [mul_div_assoc]
    linarith only [h₁,h₂,sq_nonneg ((buildChart ip.rp.fc n).fold w - (buildChart ip.rp.fc 0).fold w)]
  have hh := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_div (by positivity),pow_mul,Real.sqrt_sq hq.le] at hh
  exact hh.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hm.le) hq.le)

end FoldExit.ReducedError
