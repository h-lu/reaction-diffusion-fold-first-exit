module

public import Solution.ReducedError.TimeRegularity

@[expose] public section

/-! # Comparing the first zero heights and then the two contact states -/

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

lemma height_time (h : Entry S J q₀ n e x z r) (ht : t ∈ Icc 0 z.T) :
    (z.T-t)/8 ≤ (buildChart ip.rp.fc n).height (z.path t) := by
  rcases ht.2.eq_or_lt with rfl|hlt
  · rw [sub_self,zero_div]
    exact (h.red.red.2.2.1 _ ht).2.2.2.2.1
  linarith only [h.height ⟨ht.1,hlt⟩]

lemma contact_time_bound (h : Entry S J q₀ n e x z r) (h' : Entry S J q₀ 0 e x z' r') :
    let t := min z.T z'.T
    |z.T-z'.T| ≤ 8*|(buildChart ip.rp.fc n).height (z.path t) -
      (buildChart ip.rp.fc 0).height (z'.path t)| := by
  dsimp only
  rcases le_total z.T z'.T with hle|hle
  · rw [min_eq_left hle,abs_sub_comm z.T,abs_of_nonneg (sub_nonneg.mpr hle),
      show (buildChart ip.rp.fc n).height (z.path z.T) = 0 from h.red.red.2.2.2.2.2.1,
      zero_sub,abs_neg]
    exact le_trans (by linarith only [height_time h' ⟨h.red.red.1.le,hle⟩] :
      _ ≤ 8*(buildChart ip.rp.fc 0).height (z'.path z.T))
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  rw [min_eq_right hle,abs_of_nonneg (sub_nonneg.mpr hle),
    show (buildChart ip.rp.fc 0).height (z'.path z'.T) = 0 from h'.red.red.2.2.2.2.2.1,
    sub_zero]
  exact le_trans (by linarith only [height_time h ⟨h'.red.red.1.le,hle⟩] :
    _ ≤ 8*(buildChart ip.rp.fc n).height (z.path z'.T))
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

lemma contact_gap (ht : |z.T-z'.T| ≤ A) (hK : 0 ≤ K)
    (h : ∀ t ∈ Icc θ z.T, Sob p j (z.v-z.path t) (K*(z.T-t)))
    (h' : ∀ t ∈ Icc θ z'.T, Sob p j (z'.v-z'.path t) (K*(z'.T-t)))
    (hθ : θ ≤ min z.T z'.T)
    (hd : Sob p j (z'.path (min z.T z'.T)-z.path (min z.T z'.T)) C) :
    Sob p j (z'.v-z.v) (K*A+C) := by
  let t := min z.T z'.T
  have hh := sob_sub (h' t ⟨hθ,min_le_right _ _⟩) (h t ⟨hθ,min_le_left _ _⟩)
  have he : z'.T-t+(z.T-t) = |z.T-z'.T| := by
    unfold t
    rcases le_total z.T z'.T with hy|hy
    · rw [min_eq_left hy,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hy),sub_self,add_zero]
    rw [min_eq_right hy,abs_of_nonneg (sub_nonneg.mpr hy),sub_self,zero_add]
  rw [← mul_add,he] at hh
  have h₂ := sob_add (hh.mono (mul_le_mul_of_nonneg_left ht hK)) hd
  rwa [show z'.v-z'.path t-(z.v-z.path t)+(z'.path t-z.path t) = z'.v-z.v by abel] at h₂

structure ContactGap (ip : IncomingParams p) (n j : ℕ) (z z' : Contact) (C : ℝ) : Prop where
  time : |z.T-z'.T| ≤ C
  slow : Sob p j (z'.v-z.v) C
  mean : |critical (buildChart ip.rp.fc n) z - critical (buildChart ip.rp.fc 0) z'| ≤ C

lemma ContactGap.mono (h : ContactGap ip n j z z' C) (hc : C ≤ A) :
    ContactGap ip n j z z' A := ⟨h.time.trans hc,h.slow.mono hc,h.mean.trans hc⟩

lemma ContactGap.drop (h : ContactGap ip n j z z' C) (hi : i ≤ j) :
    ContactGap ip n i z z' C := ⟨h.time,h.slow.drop hi,h.mean⟩

end FoldExit.ReducedError
