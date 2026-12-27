module

public import Solution.Incoming.EarlyVariation

@[expose] public section

/-! # The actual and linear displacements at θ₂ = ε^(1/4)

The witnesses below retain the chosen source and the whole first
variation in addition to its limiting finite part.
-/

noncomputable section
open Set MeasureTheory Filter Topology
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {E e : ℝ} {n : ℕ}
    {x : Input} {y P : ℝ → X} {pStar : X}

structure FirstCorrection (ip : IncomingParams p) (m : Family) (n : ℕ) (x : Input)
    (y P : ℝ → X) (pStar : X) : Prop where
  frozenPath : frozen p n (m.graph n) (down p x.1) (down p x.2) y
  integrable : IntegrableOn (memoryTrace p n (m.graph n) x y) (Ici 0)
  equation : let z := contact p n m x
    mild p n 1 0 (Ico 0 z.T) (memoryValue p n (m.graph n) x y) (variationSource ip n z P) P
  limit : let z := contact p n m x
    let g := m.graph n
    Tendsto (fun r => P (z.T-r) - (Real.log r / (4*κ p n g z)) • psi p n g z)
      (𝓝[>] 0) (𝓝 pStar)

theorem LayerBox.correction (H : LayerBox ip B m E) (n : ℕ) (hx : x ∈ ball p B) :
    ∃ y P pStar, FirstCorrection ip m n x y P pStar ∧
      finitePart p n (m.graph n) (contact p n m x) x pStar := by
  have h := H.window
  have a := h.entry n x hx (E/2) ⟨half_pos h.hE,half_lt_self h.hE⟩
  obtain ⟨u,hf,hi,_⟩ := h.frozen_memory n hx
  have hc := h.charts n
  let g := buildChart ip.rp.fc n
  let z := contact p n m x
  have him : IntegrableOn (memoryTrace p n (m.graph n) x u) (Ici 0) := hi
  have hI : proj n (memoryValue p n (m.graph n) x u) = memoryValue p n (m.graph n) x u :=
    proj_memory hi
  rw [h.graph] at hc
  obtain ⟨hk,P,hm⟩ := a.red.variation_exists hc hI
  obtain ⟨pStar,hp⟩ := a.red.finite_limit hc hm
    (a.red.regular_source hc a.tube h.hb.1 a.time hm)
  refine ⟨u,P,pStar,⟨hf,him,hm,?_⟩,u,hf,him,(fun t => incomingK ip.rp.fc n (z.path t)),
    P,?_,?_,?_⟩
  · rw [h.graph]
    exact hp
  · rw [h.graph]
    exact hk
  · change mild p n 1 0 (Ico 0 z.T) (memoryValue p n (m.graph n) x u)
      (fun t => fderiv ℝ (FoldExit.slow p n (m.graph n)) (z.path t) (P t) + incomingK ip.rp.fc n (z.path t)) P
    rw [h.graph] at hm ⊢
    exact hm
  · rw [h.graph]
    exact hp

def memoryBound (ip : IncomingParams p) (b ρ : ℝ) :=
  1 / Real.sqrt b * memoryAmplitude ip ρ

lemma FirstCorrection.memory_bound (h : FirstCorrection ip m n x y P pStar)
    (H : LayerBox ip B m E) (hh : 1 ≤ p.h) (hx : x ∈ ball p B) :
    ‖memoryValue p n (m.graph n) x y‖ ≤ memoryBound ip B.b B.ρ := by
  have hz := memory_decay (Real.sqrt_pos.mpr H.window.hb.1) le_rfl
    (H.frozen_decay hh hx h.frozenPath)
  rwa [mul_zero,Real.exp_zero] at hz

def matchingCost (H : LayerBox ip B m E) (A : OperatorWindow ip) :=
  memoryCost H.S B.ρ H.γ H.L + earlyCost A B.b (memoryBound ip B.b B.ρ)

lemma FirstCorrection.initial (h : FirstCorrection ip m n x y P pStar)
    (H : LayerBox ip B m E) (A : OperatorWindow ip) (hh : 1 ≤ p.h) (hx : x ∈ ball p B)
    (he : e ∈ Ioo 0 E) (hs : MatchScale e (matchTime e/e) (matchUnit e))
    (hθ : matchTime e ≤ H.scale.d) :
    let z := contact p n m x
    let r := m.run n e x
    ‖e⁻¹ • (r.v (matchTime e/e)-z.path (matchTime e)) - P (matchTime e)‖ ≤
      matchingCost H A * matchTime e := by
  intro z r
  have hi := h.memory_bound H hh hx
  have h₁ := H.memory_matching hh hx h.frozenPath h.integrable he hs (hs.time.le.trans hθ)
  dsimp only at h₁
  rw [mul_div_cancel₀ _ he.1.ne'] at h₁
  have hv := H.window.entry n x hx e he
  have hc := H.window.charts n
  rw [H.window.graph] at hc
  have ht : matchTime e ∈ Icc 0 (B.b/2) :=
    ⟨pow_nonneg (matchUnit_pos he.1).le 4,by linarith only [hθ,H.scale.time,H.window.hb.1]⟩
  have h₂ := hv.red.early_variation hc A H.window.hb h.equation hi ht
  rw [norm_sub_rev] at h₂
  rw [matchingCost,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (heat p (matchTime e)
    (memoryValue p n (m.graph n) x y)) _).trans (add_le_add h₁ h₂)

end FoldExit.Incoming
