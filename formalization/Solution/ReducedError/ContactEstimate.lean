module

public import Solution.ReducedError.ContactGap

@[expose] public section

/-! # Uniform reduced contact comparison, retaining the input-dependent tail constant -/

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

structure Setup (ip : IncomingParams p) (B : Box) (m : Family) (E b θ : ℝ) (I : Branch) where
  D : LagBall ip
  S : StripData ip D B.b
  J : LagRates
  q₀ : ℝ
  R : ℝ
  A : ℝ
  L : ℝ
  d₀ : ℝ
  c : ℝ
  d : ℝ
  δ : ℝ
  K : ℝ
  hh : 1 ≤ p.h
  H : IncomingBox ip B m E D S J q₀
  W : Window ip B m E R A L d₀ I c d
  heR : E ≤ R
  smooth : smoothBounds p B m E (p.h-1)
  width : Width (dissipation p B.b) L d₀ θ
  near : NearFolds ip D B m b δ K
  shrink : b ≤ d₀

lemma Setup.time (h : Setup ip B m E b θ I) : θ ∈ Ioc 0 (B.b/2) :=
  ⟨h.width.pos,h.width.window.trans (h.W.time.trans (by linarith only [h.H.hb.1]))⟩

lemma Setup.first (h : Setup ip B m E b θ I) (hx : x ∈ ball p B) (n : ℕ) :
    θ < firstContact p m n x := h.time.2.trans_lt (common_time h.H hx n).1

def endpointEstimate (ip : IncomingParams p) (B : Box) (m : Family) (E b : ℝ) (I : Branch)
    (j l : ℕ) (M : ℝ) :=
  ∀ {U : Set Input} {n : ℕ} {C : ℝ}, Large p n → 0 ≤ C →
    tailEstimate p B m E U (p.h-1) 2 n C →
    ∀ x ∈ U ∩ ball p B, tiny p B.b b x →
    ContactGap ip n j (contact p n m x) (contact p 0 m x) (M*amplitude p n l 0 I C)

theorem Setup.endpoint (h : Setup ip B m E b θ I) (j l : ℕ) :
    ∃ M > 0, endpointEstimate ip B m E b I j l M := by
  obtain ⟨K,hK,hcurve⟩ := h.near.control h.H h.W.region h.smooth h.time l
  obtain ⟨M,hm,hb⟩ := reduced_common h.W h.H h.hh h.heR h.smooth h.width j l
  obtain ⟨L,hl,ht⟩ := reduced_elapsed h.H h.W.region h.smooth h.time j
  let P := 1+2*ip.rp.fc.fb.C_z
  let U₀ := 8*(K+P*M)
  let V₀ := L*U₀+M
  let A₀ := K+h.K*V₀
  have hp : 0 < P := by have := ip.rp.fc.fb.hC_z_pos; unfold P; positivity
  have hu : 0 < U₀ := by unfold U₀; positivity
  have hv : 0 < V₀ := by unfold V₀; positivity
  have hk := h.near.patch.lip
  have ha : 0 < A₀ := by unfold A₀; positivity
  refine ⟨max U₀ (max V₀ A₀),hu.trans_le (le_max_left _ _),?_⟩
  intro U n C hn hc htail x hx hx'
  let z := contact p n m x
  let z' := contact p 0 m x
  let t := min z.T z'.T
  let σ := amplitude p n l 0 I C
  have hs : 1/q p n^l ≤ σ := amplitude_floor p n l I hc
  have hs' : 0 ≤ σ := (one_div_pos.mpr (pow_pos (q_pos p n) l)).le.trans hs
  have hK' : K/q p n^l ≤ K*σ := by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hs hK.le
  have hθ : θ ≤ t := (h.first hx.2 n).le
  have h₁ := hcurve n x hx.2 hx' t ⟨hθ,min_le_left _ _⟩ t ⟨hθ,min_le_right _ _⟩
  have h₂ := hb hn hc htail x hx (tiny_mono hx' h.shrink) t ⟨hθ,le_rfl⟩
  have h₃ (i : ℕ) := h.H.entry i x hx.2 (E/2) ⟨half_pos h.H.hE,half_lt_self h.H.hE⟩
  have htime : |z.T-z'.T| ≤ U₀*σ := by
    have hv' : ‖z.path t-z'.path t‖ ≤ M*σ := by rw [norm_sub_rev]; exact h₂.norm
    refine (contact_time_bound (h₃ n) (h₃ 0)).trans (mul_le_mul_of_nonneg_left
      (h₁.1.trans (add_le_add hK' (mul_le_mul_of_nonneg_left hv' hp.le))) (by norm_num) |>.trans_eq ?_)
    unfold U₀
    ring
  have hslow : Sob p j (z'.v-z.v) (V₀*σ) := by
    rw [show V₀*σ = L*(U₀*σ)+M*σ by unfold V₀; ring]
    exact contact_gap htime hl.le (ht n x hx.2) (ht 0 x hx.2) hθ h₂
  have hmean : |critical (buildChart ip.rp.fc n) z - critical (buildChart ip.rp.fc 0) z'| ≤
      A₀*σ := by
    have hv' : ‖z.v-z'.v‖ ≤ V₀*σ := by rw [norm_sub_rev]; exact hslow.norm
    have h₄ := hcurve n x hx.2 hx' z.T (right_mem_Icc.mpr (hθ.trans (min_le_left _ _)))
      z'.T (right_mem_Icc.mpr (hθ.trans (min_le_right _ _)))
    exact h₄.2.trans ((add_le_add hK' (mul_le_mul_of_nonneg_left hv' hk.le)).trans_eq
      (by unfold A₀; ring))
  exact ⟨htime.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs'),
    hslow.mono (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hs'),
    hmean.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hs')⟩

end FoldExit.ReducedError
