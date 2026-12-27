module

public import Solution.Tails.LocalTail
public import Solution.Entry.RegularLevels

@[expose] public section

/-! # From scalar entrance germs to conditions on the reaction multipliers -/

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


lemma at_zero_dx {z : ℝ × ℝ} (h : ContDiffAt ℝ ∞ φ (z.1,z.2,0)) :
    du (zeroParam φ) z = zeroParam (dx φ) z :=
  ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk ((hasDerivAt_const z.1 z.2).prodMk
      (hasDerivAt_const z.1 (0:ℝ))))).deriv

lemma at_zero_dy {z : ℝ × ℝ} (h : ContDiffAt ℝ ∞ φ (z.1,z.2,0)) :
    dv (zeroParam φ) z = zeroParam (dy φ) z :=
  ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk ((hasDerivAt_id' z.2).prodMk
      (hasDerivAt_const z.2 (0:ℝ))))).deriv

structure LocalRule (φ : Reaction) (b : ℝ) (i : ℕ) (c : ℝ) (z : ℝ × ℝ) : Prop where
  vertical : 0 < i → frozenAt (dy φ) b z
  horizontal : 1 < i → frozenAt (dx φ) b z
  constant : 1 < i → zeroParam (dy φ) z = c

lemma local_rule {x : ℝ × ℝ}
    (hd : ∀ᶠ z : ℝ × ℝ in 𝓝 x, ContDiffAt ℝ ∞ φ (z.1,z.2,0))
    (h : ∀ᶠ z in 𝓝 x, Entry.structuredAt (zeroParam φ) i x z) :
    ∃ c, ∀ᶠ z in 𝓝 x, LocalRule φ x.2 i c z := by
  have ht : Tendsto (fun z : ℝ × ℝ => (z.1,x.2)) (𝓝 x) (𝓝 x) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds
  refine ⟨dv (zeroParam φ) x,?_⟩
  filter_upwards [h,hd,ht.eventually hd] with z hz hd₁ hd₂
  exact ⟨fun hi => (at_zero_dy (z:=z) hd₁).symm.trans
      ((hz.1 hi).trans (at_zero_dy (z:=(z.1,x.2)) hd₂)),
    fun hi => (at_zero_dx (z:=z) hd₁).symm.trans
      (((hz.2 hi).2).trans (at_zero_dx (z:=(z.1,x.2)) hd₂)),
    fun hi => (at_zero_dy (z:=z) hd₁).symm.trans (hz.2 hi).1⟩

theorem finite_rules (h : Entry.RegularPoint p B.b) (hi : index p B = some i) :
    ∃ a b, ∀ᶠ z in 𝓝 (Entry.point p B.b),
      LocalRule p.f B.b i a z ∧ LocalRule p.g B.b i b z := by
  have he := Entry.multipliers h hi
  obtain ⟨a,ha⟩ := local_rule (φ:=p.f) (h.smooth.mono fun _ hz =>
    contDiffAt_f_reaction hz.1) (he.mono fun _ hz => hz.1)
  obtain ⟨b,hb⟩ := local_rule (φ:=p.g) (h.smooth.mono fun _ hz => hz.2)
    (he.mono fun _ hz => hz.2)
  exact ⟨a,b,ha.and hb⟩

theorem infinite_rules (h : Entry.RegularPoint p B.b) (hi : index p B = none) :
    ∃ b, ∀ᶠ z in 𝓝 (Entry.point p B.b),
      zeroParam (dx p.g) z = 0 ∧ zeroParam (dy p.g) z = b := by
  obtain ⟨b,hb⟩ := Entry.exceptional_multipliers (h.affine.mp hi)
  refine ⟨b,?_⟩
  filter_upwards [hb,h.smooth] with z hz h'
  exact ⟨(at_zero_dx (z:=z) h'.2).symm.trans hz.1,(at_zero_dy (z:=z) h'.2).symm.trans hz.2⟩

end FoldExit.Tails
