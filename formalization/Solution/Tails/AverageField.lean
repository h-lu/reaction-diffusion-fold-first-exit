module

public import Solution.Tails.SobProduct

@[expose] public section

/-! # Composition averaged along a segment of paired fields -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Tails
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


def mix {V : Type*} [Add V] [SMul ℝ V] (a b : V) (s : ℝ) := (1-s) • a + s • b

lemma mix_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : V} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖mix a b s‖ ≤ A := by
  apply le_trans (norm_add_le _ _)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left hb hs.1)).trans_eq (by ring)

lemma mix_sob (ha : Sob p k w A) (hb : Sob p k y A) (hs : s ∈ Icc (0:ℝ) 1) :
    Sob p k (mix w y s) A := by
  apply of_lift
  intro N
  simp only [mix,map_add,map_smul]
  exact mix_norm (lift_bound ha N) (lift_bound hb N) hs

lemma mix_fast (ha : FastData p k w t A) (hb : FastData p k y t A) (hs : s ∈ Icc (0:ℝ) 1) :
    FastData p k (mix w y s) t A := by
  refine ⟨mix_sob ha.base hb.base hs,?_,?_⟩
  · intro N hN
    rw [← high_apply,mix,map_add,map_smul,map_smul,high_apply,high_apply]
    exact mix_sob (ha.tail N hN) (hb.tail N hN) hs
  intro ht N hN
  rw [← projCLM_eq_proj,mix,map_add,map_smul,map_smul,projCLM_eq_proj,projCLM_eq_proj]
  exact mix_sob (ha.cap ht N hN) (hb.cap ht N hN) hs

def between (p : Model) (φ : Reaction) (e : ℝ) (w y : X) (e' : ℝ) (w' y' : X) (s : ℝ) :=
  react p φ (mix e e' s) (mix w w' s) (mix y y' s)

def chord (p : Model) (φ : Reaction) (e : ℝ) (w y : X) (e' : ℝ) (w' y' : X) :=
  ∫ s in (0:ℝ)..1, between p φ e w y e' w' y' s

structure Range (p : Model) (R C e : ℝ) (w y : X) : Prop where
  cover : embedding p*C ≤ R
  small : |e| ≤ R
  fast : ‖w‖ ≤ C
  slow : ‖y‖ ≤ C

lemma Range.inside (h : Range p R C e w y) (hL : 0 < p.L) :
    inDomain (value p w) (value p y) e R :=
  domain_of_bound hL h.fast h.slow h.cover h.small

lemma Range.mix (h : Range p R C e w y) (h' : Range p R C e' w' y')
    (hs : s ∈ Icc (0:ℝ) 1) :
    Range p R C (mix e e' s) (mix w w' s) (mix y y' s) :=
  ⟨h.cover,by
    simpa only [Real.norm_eq_abs] using mix_norm (a:=e) (b:=e') (A:=R)
      (by rw [Real.norm_eq_abs]; exact h.small) (by rw [Real.norm_eq_abs]; exact h'.small) hs,mix_norm h.fast h'.fast hs,mix_norm h.slow h'.slow hs⟩

lemma between_cont (hL : 0 < p.L) (hφ : regularOn φ R) (h : Range p R C e w y)
    (h' : Range p R C e' w' y') :
    ContinuousOn (between p φ e w y e' w' y') (Icc 0 1) := by
  intro s hs
  have hi := (h.mix h' hs).inside hL
  have hc := (contDiffAt_pointwise (r:=φ) (e:=mix e e' s) (u:=mix w w' s)
    (v:=mix y y' s) hL (fun x _ => hφ _ (hi x))).continuousAt
  have he : Continuous (fun b => (mix e e' b,mix w w' b,mix y y' b)) := by unfold mix; fun_prop
  exact (hc.comp (f:=fun b => (mix e e' b,mix w w' b,mix y y' b)) (he.continuousAt (x:=s))).continuousWithinAt

lemma sob_integral (hc : ContinuousOn u (Icc (0:ℝ) 1)) (hb : ∀ s ∈ Icc (0:ℝ) 1, Sob p k (u s) A) :
    Sob p k (∫ s in (0:ℝ)..1, u s) A := by
  apply of_lift
  intro N
  rw [← (lift p N k).intervalIntegral_comp_comm (hc.intervalIntegrable_of_Icc zero_le_one)]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ ?_)
    (intervalIntegrable_const (c:=A))).trans_eq ?_
  · intro s hs
    exact lift_bound (hb s (Ioc_subset_Icc_self hs)) _
  simp

end FoldExit.Tails
