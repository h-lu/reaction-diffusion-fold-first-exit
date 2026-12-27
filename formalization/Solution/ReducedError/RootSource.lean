module

public import Solution.ReducedError.SmoothGap

@[expose] public section

/-! # Integrable Lipschitz constant on the two reduced branches -/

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

def slowAt (ip : IncomingParams p) (n : ℕ) (y : X) := slow p n (buildChart ip.rp.fc n) y

lemma root_factor (ip : IncomingParams p) (ht : t ∈ Ioc (0:ℝ) 1)
    (hK : 0 < K) (hδ : 0 ≤ δ) (hc : 0 ≤ C) :
    let L := 1 + rootCost ip*(K+1)
    δ+C ≤ L*(Real.sqrt t)⁻¹*(δ+C) ∧
    rootCost ip*(K*δ+C) ≤ Real.sqrt t*(L*(Real.sqrt t)⁻¹*(δ+C)) := by
  intro L
  have hk := rootCost_pos ip
  have hp := Real.sqrt_pos.mpr ht.1
  have h₁ : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have h₂ := (one_le_inv₀ hp).mpr (Real.sqrt_le_one.mpr ht.2)
  refine ⟨le_mul_of_one_le_left (add_nonneg hδ hc) (one_le_mul_of_one_le_of_one_le h₁ h₂),?_⟩
  rw [← mul_assoc,← mul_assoc,mul_comm (Real.sqrt t) L,mul_assoc L,mul_inv_cancel₀ hp.ne',mul_one]
  unfold L
  linarith only [hδ,hc,mul_nonneg hk.le (mul_nonneg hK.le hc),mul_nonneg hk.le hδ]

lemma root_source (hR : Region ip R) (hA : 0 ≤ A) (j l : ℕ) :
    ∃ M > (0:ℝ), ∀ {n : ℕ} {t δ C : ℝ} {y y' : X}, t ∈ Ioc (0:ℝ) 1 →
      Root ip 0 y t → Root ip n y' t → avg y = avg y' →
      Fields p (j+2*l) (lowerAt ip 0 y) y A → Fields p (j+2*l) (lowerAt ip n y') y' A →
      1/q p n^l ≤ δ → Sob p j (y-y') C →
      Sob p j (slowAt ip 0 y - slowAt ip n y') (M*(Real.sqrt t)⁻¹*(δ+C)) := by
  obtain ⟨K,hK,hb⟩ := equilibrium_tail hR hA l
  obtain ⟨M,hm,hi⟩ := shape_source hR hA j l
  let L := 1 + rootCost ip*(K+1)
  have := rootCost_pos ip
  refine ⟨M*L,by unfold L; positivity,?_⟩
  intro n t δ C y y' ht h h' hav hu hv hδ hy
  have hδ₀ := (one_div_pos.mpr (pow_pos (q_pos p n) l)).le.trans hδ
  have hK' : K/q p n^l ≤ K*δ := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left hδ hK.le
  have h₁ := hb (show opposite n 0 n from Or.inr ⟨rfl,rfl⟩)
    h.equil (hu.slow.drop (Nat.le_add_left _ _))
  have h₂ := hb (show opposite n n 0 from Or.inl ⟨rfl,rfl⟩)
    h'.equil (hv.slow.drop (Nat.le_add_left _ _))
  have hx := h.fields h' ht.2 (h₁.trans hK') (h₂.trans hK') hav
  obtain ⟨ha,hc⟩ := root_factor ip ht hK hδ₀ hy.nn
  have hw := le_of_mul_le_mul_left (hx.trans ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hy.norm) this.le).trans hc)) (Real.sqrt_pos.mpr ht.1)
  rw [mul_assoc M,mul_assoc M]
  exact (hi h.equil h'.equil hu hv
    (hδ.trans ((le_add_of_nonneg_right hy.nn).trans ha)) hw
    (hy.mono ((le_add_of_nonneg_left hδ₀).trans ha))).slow

end FoldExit.ReducedError
