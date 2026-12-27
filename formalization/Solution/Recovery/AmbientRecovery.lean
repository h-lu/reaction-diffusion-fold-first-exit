module

public import Solution.Recovery.PositiveTail

@[expose] public section

/-! # Close the entrance comparison in the ambient space -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Recovery
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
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

lemma ambient_recovery (p : Model) (hγ : 0 < γ) (hl : 0 < L)
    (hθ : Width γ L d₀ θ) (hK : 0 < K) :
    ∃ M > (0:ℝ), ∀ {n : ℕ} {e T s t A : ℝ} {I : Branch} {r r' : Run},
      Controlled p n (p.h-1) e T γ L I r r' → e*T = θ → s ∈ Icc (T/4) (T/2) →
      0 ≤ A → weightedError p n e I r r' s ≤ restartCost γ L θ*A →
      (∀ x ∈ Icc (T/4) T, omittedSize n r' x ≤ K*A) → t ∈ Icc (7*T/8) T →
      atDistance p 0 r r' t (M*A) := by
  have hp := hθ.pos
  obtain ⟨M,hm,hi⟩ := recover_indices hγ hl.le (p.h-1+2)
    (show θ/8 ∈ Ioc (0:ℝ) 1 from ⟨by positivity,by linarith only [hθ.one]⟩)
  let D := delayCost γ L (θ/4)
  let P := restartCost γ L θ
  let J := K+D*(P+2*(L*K))
  have hD : 0 < D := delayCost_pos hγ hl.le (by positivity)
  have hP : 0 < P := restartCost_pos hγ hl hp
  have hj : K ≤ J := le_add_of_nonneg_right (by positivity)
  have hj' := hK.trans_le hj
  refine ⟨M*J+K,by positivity,?_⟩
  intro n e T s t A I r r' h hT hs ha hw hd ht
  have ht' := h.stable.length
  have he := h.stable.diff.pos
  have hsub : Icc (3*T/4) T ⊆ Icc (T/4) T :=
    Icc_subset_Icc_left (by linarith only [ht'])
  have hb (x : ℝ) (hx : x ∈ Icc (3*T/4) T) :
      omittedSize n r' x ≤ J*A ∧ errSize p n (p.h-1+2) r r' x ≤ J*A := by
    refine ⟨(hd x (hsub hx)).trans (mul_le_mul_of_nonneg_right hj ha),?_⟩
    refine (delayed_weak h hθ hT hs (mul_nonneg hK.le ha) hd hx).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add hw le_rfl) hD.le).trans ?_
    change D*(P*A+_) ≤ J*A
    unfold J
    linarith only [mul_nonneg hK.le ha]
  have htx : t ∈ Icc (3*T/4) T := ⟨by linarith only [ht.1,ht'],ht.2⟩
  have hy := hi h le_rfl (by positivity : 0 ≤ 3*T/4) htx
    (by linarith only [hT,mul_le_mul_of_nonneg_left ht.1 he.le]) (mul_nonneg hj'.le ha) hb
  rw [add_mul,mul_assoc]
  exact atDistance.of_zero hy (hd t (hsub htx))

def entranceEstimate (p : Model) (B : Box) (m : Family) (E d₀ θ : ℝ) (I : Branch)
    (j l : ℕ) (M : ℝ) :=
  ∀ {U : Set Input} {n : ℕ} {C : ℝ}, Large p n → 0 ≤ C →
    tailEstimate p B m E U (p.h-1) 2 n C →
    ∀ x ∈ U ∩ ball p B, tiny p B.b d₀ x → ∀ e ∈ Ioo 0 E, e < d₀ → e ≤ 1 →
    let T := θ/e
    let r := m.run n e x
    let r' := m.run 0 e x
    T ≤ min r.t r'.t ∧ ∀ t ∈ Icc (7*T/8) T,
      atDistance p j r r' t (M*amplitude p n l e I C)

theorem entrance_ambient (W : Window ip B m E R A L d₀ I c d)
    (H : IncomingBox ip B m E D S J q₀) (hh : 1 ≤ p.h)
    (hs : smoothBounds p B m E (p.h-1)) (hθ : Width (dissipation p B.b) L d₀ θ) (l : ℕ) :
    ∃ M > 0, entranceEstimate p B m E d₀ θ I 0 l M := by
  obtain ⟨K,hK,hb⟩ := positive_omitted hs ⟨hθ.pos,hθ.one⟩ l
  obtain ⟨M,hm,hi⟩ := ambient_recovery p W.slope W.bound.pos hθ hK
  refine ⟨M,hm,?_⟩
  intro U n C hn hc htail x hx hx' e he he' he₁ T r r'
  have hT : e*T = θ := mul_div_cancel₀ _ he.1.ne'
  obtain ⟨ht,s,hst,hw⟩ := W.restart H hh hθ hn hx hx' he he' he₁ hc htail
  have h := of_compared (W.comparison H hx.2 hx' he he' he₁
    (div_pos hθ.pos he.1).le (hT.trans_le hθ.window) n) he₁
  refine ⟨ht,fun t ht' => hi h hT hst (amplitude_pos hc p n l he.1 I).le ?_ ?_ ht'⟩
  · rw [mul_assoc] at hw
    exact hw.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (by have := q_pos p n; positivity)) (restartCost_pos W.slope W.bound.pos hθ.pos).le)
  · intro t ht'
    exact (hb n x hx.2 e he T hT (le_min_iff.mp ht).2 t ht').trans
      (amplitude_tail hc p n l he.1 I hK.le)

end FoldExit.Recovery
