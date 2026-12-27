module

public import Solution.Alignment.ArcInverse

@[expose] public section

/-! # Matching the second time to the first by equality of means -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Alignment
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.Recovery FoldExit.ReducedError FoldExit.CoeffError
variable {p : Model} {ip : IncomingParams p} {fc : FoldChartParams p} {gp : GraphParams p}
  {k i j n N l : ℕ} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T e σ L D₀ : ℝ} {x : Input} {w y v u : X} {z z' : Contact}
  {r r' : Run} {h : Setup ip B m E b θ I} {H : OperatorWindow ip}
variable {Y : ℝ} {u' v' V W : X}
variable {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ}
variable {P : Transport.Paths h l e σ}
open FoldExit.Transport FoldExit.AiryPole FoldExit.AiryAsymp
variable {G₀ : SpatialWindow ip} {a U D₁ δ ξ τ : ℝ} {q : ScalarData} {g : Chart}
open FoldExit.Crossing
variable {u₀ v₀ f g₀ Z : X} {N₀ R₀ : ℝ}
variable {o : ℝ → ℝ} {s' t' : ℝ} {m₀ : ℕ}

def ratio (p : Model) (n m₀ : ℕ) (e : ℝ) (r r' : Run) (t t' : ℝ) :=
  (speedAt p m₀ e r' t')⁻¹ * speedAt p n e r t

structure Clock (p : Model) (n m₀ : ℕ) (e : ℝ) (r r' : Run) (s T : ℝ)
    (o : ℝ → ℝ) : Prop where
  first : o T ∈ Icc s r'.t
  last : o r.t = r'.t
  range : MapsTo o (Icc T r.t) (Icc s r'.t)
  equal : ∀ x ∈ Icc T r.t, mean r' (o x) = mean r x
  mono : MonotoneOn o (Icc T r.t)
  cont : ContinuousOn o (Icc T r.t)
  deriv : ∀ x ∈ Ioc T r.t, HasDerivWithinAt o (ratio p n m₀ e r r' x (o x)) (Iic x) x

lemma match_clock (a : Arc p B n e r s δ Y) (b : Arc p B m₀ e r' s δ Y)
    (hT : T ∈ Icc s r.t) (ht : t ∈ Icc s r'.t) (h₀ : mean r T = mean r' t) :
    ∃ o, Clock p n m₀ e r r' s T o ∧ o T = t := by
  obtain ⟨f,hf⟩ := b.inverse
  have hi := Icc_subset_Icc hT.1 (le_refl r.t)
  have hm : MapsTo (mean r) (Icc T r.t) (Icc (mean r' s) B.ρ) := by
    intro x hx
    exact ⟨(b.forward ht).1.trans (h₀.symm.trans_le
      (a.strict.monotoneOn hT (hi hx) hx.1)),(a.forward (hi hx)).2⟩
  have hs : (f ∘ mean r) T = t := by rw [Function.comp_apply,h₀,hf.left b ht]
  refine ⟨f ∘ mean r,⟨hs.symm ▸ ht,?_,hf.interval.comp hm,
    fun _ hx => hf.right _ (hm hx), (hf.mono b).comp (a.strict.monotoneOn.mono hi) hm,
    (hf.cont b).comp (a.cont.mono hi) hm,?_⟩,hs⟩
  · rw [Function.comp_apply,a.hit,← b.hit]
    exact hf.left b (right_mem_Icc.mpr b.time.le)
  intro x hx
  have hx' := Ioc_subset_Icc_self hx
  exact ((hf.deriv b (hm hx')).comp x
    (a.deriv _ (hi hx')).hasDerivWithinAt hm).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hx)

lemma Clock.pull (q : Clock p n m₀ e r r' s T o) (ht : t ∈ Ioc T r.t)
    {f : ℝ → X} (hd : HasDerivWithinAt f v (Iic (o t)) (o t)) :
    HasDerivWithinAt (f ∘ o) (ratio p n m₀ e r r' t (o t) • v) (Iic t) t := by
  have hi : MapsTo o (Icc T t) (Iic (o t)) :=
    fun x hx => q.mono ⟨hx.1,hx.2.trans ht.2⟩ (Ioc_subset_Icc_self ht) hx.2
  exact (hd.scomp t ((q.deriv t ht).mono Icc_subset_Iic_self) hi).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLE_of_mem (right_mem_Ioc.mpr ht.1))

end FoldExit.Alignment
