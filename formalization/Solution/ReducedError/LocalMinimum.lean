module

public import Solution.ReducedError.Minima

@[expose] public section

/-! # Uniform control of both critical parameters along small reduced paths -/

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

structure NearFolds (ip : IncomingParams p) (D : LagBall ip) (B : Box) (m : Family)
    (d₀ δ L : ℝ) : Prop where
  pos : 0 < d₀
  patch : Patch ip D δ L
  inside : ∀ n, ∀ x ∈ ball p B, tiny p B.b d₀ x →
    let z := contact p n m x
    ∀ t ∈ Icc 0 z.T, ‖Q (z.path t)‖ < δ

lemma near_folds (ha : admissible p) (H : IncomingBox ip B m E D S J q₀) (hd : 0 < d₀) :
    ∃ b ∈ Ioc 0 d₀, ∃ δ L, NearFolds ip D B m b δ L := by
  obtain ⟨δ,L,hp⟩ := patch_exists ha D
  have hA := (H.charts 0).1
  rw [H.graph] at hA
  obtain ⟨d,h,_,hb⟩ := small_reduced_fluct ip.rp (B:=⟨B.b,B.ρ,0,0⟩) H.hb H.hρ hA hp.pos
  let b := min d₀ (d/2)
  have hb' : b ∈ Ioc 0 d₀ := ⟨lt_min hd (half_pos h),min_le_left _ _⟩
  refine ⟨b,hb',δ,L,hb'.1,hp,?_⟩
  intro n x hx hx'
  have h₁ := (avg_down ha.2.1 x.2).trans hx.1
  have h₂ := (down_distance ha.2.1 x.2 B.b).trans_lt (hx'.2.trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self h)))
  unfold contact
  rw [H.red]
  exact hb n _ h₁ h₂

lemma tiny_mono {β : ℝ} (h : tiny p β a x) (he : a ≤ b) : tiny p β b x :=
  ⟨h.1.trans he,h.2.trans he⟩

lemma q_dist (w y : X) : ‖Q w-Q y‖ ≤ ‖w-y‖ := by
  rw [← QCLM_eq_Q,← QCLM_eq_Q,← map_sub,QCLM_eq_Q]
  exact norm_Q_le _

lemma NearFolds.control (h : NearFolds ip D B m d₀ δ L)
    (H : IncomingBox ip B m E D S J q₀) (hR : Region ip R) (hs : smoothBounds p B m E k)
    (hθ : θ ∈ Ioc 0 (B.b/2)) (l : ℕ) :
    ∃ K > (0:ℝ), ∀ n, ∀ x ∈ ball p B, tiny p B.b d₀ x →
      let z := contact p n m x
      let z' := contact p 0 m x
      let g := buildChart ip.rp.fc n
      let g' := buildChart ip.rp.fc 0
      ∀ t ∈ Icc θ z.T, ∀ t' ∈ Icc θ z'.T,
      let y := z.path t
      let y' := z'.path t'
      |g.height y-g'.height y'| ≤ K/q p n^l + (1+2*ip.rp.fc.fb.C_z)*‖y-y'‖ ∧
      |g.fold (Q y)-g'.fold (Q y')| ≤ K/q p n^l + L*‖y-y'‖ := by
  have ht : θ ∈ Ioc (0:ℝ) 1 := ⟨hθ.1,by linarith only [hθ.2,H.hb.2,ip.rp.hb_max_one]⟩
  obtain ⟨A,hA,hb⟩ := reduced_regularity H hs ht hθ.2 (2*(l*2))
  obtain ⟨K,hK,hm⟩ := h.patch.minima hR hA.le l
  refine ⟨K,hK,?_⟩
  intro n x hx hx' z z' g g' t h₁ t' h₂ y y'
  have ht₁ : t ∈ Icc 0 z.T := ⟨hθ.1.le.trans h₁.1,h₁.2⟩
  have ht₂ : t' ∈ Icc 0 z'.T := ⟨hθ.1.le.trans h₂.1,h₂.2⟩
  have hp : proj n (Q y) = Q y := by
    rw [proj_Q_comm,show proj n y = y from ((input_red H n hx).red.2.2.1 _ ht₁).1.1]
  have hy := h.inside n x hx hx' t ht₁
  have hy' := h.inside 0 x hx hx' t' ht₂
  obtain ⟨hc,hf⟩ := hm hp (avg_Q _) hy (sob_Q (hb n x hx t ht₁ h₁.1).slow)
  refine ⟨(abs_sub_le _ (g'.height y) _).trans (add_le_add ?_
    (height_lip ip.rp.fc 0 (hy.trans_le h.patch.small) (hy'.trans_le h.patch.small))),
    (abs_sub_le _ (g'.fold (Q y)) _).trans (add_le_add hf ?_)⟩
  · rw [Chart.height,Chart.height,sub_sub_sub_cancel_left,abs_sub_comm]
    exact hc
  exact (h.patch.fold (avg_Q _) (avg_Q _) hy hy').trans
    (mul_le_mul_of_nonneg_left (q_dist _ _) h.patch.lip.le)

end FoldExit.ReducedError
