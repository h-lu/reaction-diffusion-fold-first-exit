module

public import Solution.ReducedError.RootSource

public section

/-! # Uniform approximation of a Sobolev ball by continuous finite lifts -/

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

lemma lift_projected (p : Model) (hN : 0 < N) (j : ℕ) (w : X) :
    Sob p j (proj N w) ‖lift p N j w‖ := by
  have he : lower p j (lift p N j w) = proj N w := by
    ext i
    simp only [lower_apply,lift_apply,multiplier,proj_apply,or_iff_right hN.ne']
    split
    · exact mul_div_cancel_left₀ _ (Real.sqrt_pos_of_pos (pow_pos (q_pos p i) j)).ne'
    simp
  rw [← he]
  exact sob_lower _ _ _

lemma finite_approx (hL : 0 < p.L) (j : ℕ) (A : ℝ) (hδ : 0 < δ) :
    ∃ N > (0:ℕ), ∀ w, Sob p (j+2) w A →
      Sob p j w (‖lift p N j w‖+δ) := by
  obtain ⟨N,hN,hq⟩ := Wave.mu_large hL (A/δ)
  have hy : A/q p N ≤ δ := by
    rw [div_le_iff₀ (q_pos _ _),mul_comm]
    exact (div_le_iff₀ hδ).mp ((hq _ le_rfl).trans (le_add_of_nonneg_left zero_le_one))
  refine ⟨N,hN,fun w hw => ?_⟩
  have ht := gain_tail (l:=1) (k:=j) hw N
  rw [pow_one] at ht
  have he := sob_add (lift_projected p hN j w) (ht.mono hy)
  rwa [high,add_sub_cancel] at he

lemma heat_majorant (h : mild p n 1 s (Icc s T) w f u) (ht : t ∈ Icc s T)
    (hg : ContinuousOn F (Icc s t)) (hb : ∀ x ∈ Icc s t, ‖f x‖ ≤ F x) :
    ‖u t‖ ≤ ‖w‖ + ∫ x in s..t, F x := by
  have he := (h.2.2 t ht).2.2
  simp only [one_mul] at he
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (norm_heat_le p (sub_nonneg.mpr ht.1) w)
    (intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall ?_)
      (hg.intervalIntegrable_of_Icc ht.1)))
  intro x hx
  exact (norm_heat_le p (sub_nonneg.mpr hx.2) _).trans (hb x ⟨hx.1.le,hx.2⟩)

lemma sob_gronwall (hL : 0 < p.L) (hl : 0 ≤ L) (hδ : 0 < δ)
    (hs : T-s ≤ 1) (ht : t ∈ Ico s T) (h : mild p n 1 s (Icc s T) w f u)
    (hw : Sob p j w C) (hb : ∀ x ∈ Icc s t, Sob p (j+2) (u x) A)
    (hf : ∀ x ∈ Icc s t, ∀ M, Sob p j (u x) M →
      Sob p j (f x) (L*(Real.sqrt (T-x))⁻¹*(δ+M))) :
    Sob p j (u t) (Real.exp (2*L)*(2*δ+C)) := by
  obtain ⟨N,hN,hk⟩ := finite_approx hL j A hδ
  let g := fun x => 2*δ + ‖lift p N j (u x)‖
  have hu := lifted_mild zero_le_one h N j
  have hi := Icc_subset_Icc_right (b:=s) ht.2.le
  have hg : ContinuousOn g (Icc s t) := continuousOn_const.add (hu.2.1.norm.mono hi)
  have hC := hw.nn
  have hx : g t ≤ Real.exp (2*L)*(2*δ+C) := by
    apply half_gronwall ht.1 ht.2 hs hl (by positivity) hg
    intro y hy
    have hsub := Icc_subset_Icc_right (b:=s) hy.2
    have hc : ContinuousOn (fun x => L*(Real.sqrt (T-x))⁻¹*g x) (Icc s y) :=
      (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id' _)).sqrt.inv₀
        fun _ h => (Real.sqrt_pos.mpr (sub_pos.mpr ((hsub h).2.trans_lt ht.2))).ne')).mul
          (hg.mono hsub)
    have h₁ := heat_majorant hu (hi hy) hc (fun x hx => by
      have h₂ := hf x (hsub hx) _ (hk _ (hb x (hsub hx)))
      rw [show δ+(‖lift p N j (u x)‖+δ) = g x by unfold g; ring] at h₂
      exact lift_bound h₂ N)
    unfold g at *
    linarith only [h₁,lift_bound hw N]
  exact (hk _ (hb t (right_mem_Icc.mpr ht.1))).mono
    (le_trans (by unfold g; linarith only [hδ] : _ ≤ g t) hx)

end FoldExit.ReducedError
