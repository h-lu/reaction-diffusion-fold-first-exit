module

public import Solution.ReducedError.RootEstimate

public section

/-! # High order source differences for the full and truncated equations -/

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

lemma project_source (n : ℕ) (w w' : X) :
    proj 0 w - proj n w' = w-w' + high n w' := by rw [high,proj_zero]; abel

lemma project_slow (p : Model) (n : ℕ) (e : ℝ) (w y w' y' : X) :
    FoldExit.G p 0 e w y - FoldExit.G p n e w' y' =
      Q (react p p.g e w y - react p p.g e w' y') + high n (FoldExit.G p 0 e w' y') := by
  rw [FoldExit.G,FoldExit.G,FoldExit.G,add_sub_add_left_eq_sub,high,proj_zero,proj_zero,
    ← projCLM_eq_proj n (flat _ + _),map_add,projCLM_eq_proj,proj_flat,projCLM_eq_proj,
    add_sub_add_left_eq_sub,← QCLM_eq_Q (_-_),map_sub,QCLM_eq_Q,QCLM_eq_Q,react,react]
  abel

lemma source_change (hR : Region ip R) (hA : 0 ≤ A) (j l : ℕ) :
    ∃ L > (0:ℝ), ∀ {n : ℕ} {e C : ℝ} {w y w' y' : X},
      Range p R ip.R_inc e w y → Range p R ip.R_inc e w' y' →
      Fields p (j+2*l) w y A → Fields p (j+2*l) w' y' A →
      1/q p n^l ≤ C → Fields p j (w-w') (y-y') C →
      Fields p j (FoldExit.F p 0 e w y - FoldExit.F p n e w' y')
        (FoldExit.G p 0 e w y - FoldExit.G p n e w' y') (L*C) := by
  have hp := ip.rp.fc.fb.hL
  obtain ⟨K,hK,hb⟩ := hR.source (j+2*l)
  obtain ⟨L,hl,hf⟩ := field_lip hp hR.fast ip.hR_inc_pos.le hR.cover j hA
  obtain ⟨M,hm,hg⟩ := field_lip hp hR.slow ip.hR_inc_pos.le hR.cover j hA
  refine ⟨max L M + K*(1+A),by positivity,?_⟩
  intro n e C w y w' y' h h' hu hv hC hd
  have h₁ := hu.drop (show j ≤ j+2*l by omega)
  have h₂ := hv.drop (show j ≤ j+2*l by omega)
  have hx := hb 0 h'.small h'.fast h'.slow hv
  have hc : K*(1+A)/q p n^l ≤ K*(1+A)*C := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left hC (by positivity)
  have ht := gain_tail hx.fast n
  rw [FoldExit.F,proj_zero] at ht
  rw [project_slow,FoldExit.F,FoldExit.F,project_source,add_mul]
  exact ⟨(sob_add (hf h' h h₂ h₁ hd) ht).mono
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.fast.nn) hc),
    (sob_add (sob_Q (hg h' h h₂ h₁ hd)) (gain_tail hx.slow n)).mono
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.fast.nn) hc)⟩

lemma lap_gain (h : lap p w (-y)) (hw : Sob p j w C) (hf : Sob p j y K) :
    Sob p (j+2) w (C+K) := by
  refine ⟨add_nonneg hw.nn hf.nn,fun N => ?_⟩
  refine le_trans (le_of_eq ?_) ((sob_add hw hf).finite N)
  unfold weights
  apply Finset.sum_congr rfl
  intro i hi
  have hy := h i
  simp only [lp.coeFn_neg,Pi.neg_apply,neg_mul,neg_inj] at hy
  rw [lp.coeFn_add,Pi.add_apply,hy,pow_add,q]
  ring

lemma Equilibrium.gain_sub (h : Equilibrium ip n a w y) (h' : Equilibrium ip n' a' w' y')
    (hw : Sob p j (w-w') C)
    (hf : Sob p j (FoldExit.F p n 0 w y - FoldExit.F p n' 0 w' y') K) :
    Sob p (j+2) (w-w') (C+K) := by
  refine lap_gain ?_ hw hf
  intro i
  have hy := h.elliptic i
  have hy' := h'.elliptic i
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_neg,Pi.neg_apply] at hy hy' ⊢
  linarith only [hy,hy']

end FoldExit.ReducedError
