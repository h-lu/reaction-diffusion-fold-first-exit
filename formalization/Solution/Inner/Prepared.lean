module

public import Solution.Inner.TermsSize

@[expose] public section

/-! # A common parameter interval with uniform heat and orbit controls -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
variable {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
open FoldExit.AiryPole FoldExit.AiryAsymp
variable {R σ L U P : ℝ} {ψ : X}
variable {T : ℝ}
variable {N : ℝ} {q : ScalarData} {g : Chart}
open MeasureTheory FoldExit.Outgoing
variable {k c l : ℝ} {f : ℝ → ℝ} {G₀ : ℝ → X}
variable {o : ℝ → ℝ} {Q : ℝ}
variable {Z : ℝ → ℝ → X} {fc : FoldChartParams p}
variable {m : Family} {E E' : ℝ} {y W : ℝ → X} {u : Exit} {F : PassageBox ip B m E}

structure Prepared (F : PassageBox ip B m E) (H : SpatialWindow ip) (A : OperatorWindow ip)
    (E' K C L R U P Y : ℝ) : Prop where
  interval : E' ∈ Ioc 0 E
  remainder : GraphRemainder ip P
  bounds : ∀ n, ∀ x ∈ ball p B, ∀ y W w, FirstCorrection ip m n x y W w →
    ∀ e ∈ Ioo 0 E',
      let z := contact p n m x
      Flight F.layer.S F.layer.J F.layer.q₀ n e x z (m.run n e x) H A (unitOf e)
        F.M w K C L R U F.C ∧
      HeatBounds p z (psi p n (buildChart ip.rp.fc n) z) w (unitOf e) Y ∧
      16*unitOf e^16 ≤ B.ρ/2

theorem PassageBox.prepare (F : PassageBox ip B m E) (hh : 1 ≤ p.h)
    (H : SpatialWindow ip) (A : OperatorWindow ip) :
    ∃ E' K C L R U P Y, Prepared F H A E' K C L R U P Y := by
  obtain ⟨K,_,C,_,L,_,R,_,U,_,hf⟩ := F.flights hh H A
  obtain ⟨P,hP⟩ := graph_remainder ip
  obtain ⟨Y,h₁,h₂,h₃⟩ := heat_constant F.layer.J A B.b F.M (starModulus F.layer A F.M)
  have he := F.layer.window.hE
  have hs := small_heat_window F.layer.window.hb.1
  have ha := small_power 16 (by decide : 0 < 16) (half_pos F.layer.window.hρ)
  obtain ⟨d,hd,hu⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' he).mp (hf.and (hs.and ha))
  refine ⟨min E d,K,C,L,R,U,P,Y,⟨lt_min he hd,min_le_left _ _⟩,hP,?_⟩
  intro n x hx y W w h e he' z
  obtain ⟨hm,ht,hg⟩ := hu (show e ∈ Ioo 0 d from ⟨he'.1,he'.2.trans_le (min_le_right _ _)⟩)
  have f := hm n x hx y W w h
  exact ⟨f,f.heat_bounds ht (fun _ hv => h.star_heat F.layer A hh hx F.path hv) h₁ h₂ h₃,hg.le⟩

lemma Prepared.crosses (h : Prepared F H A E' K C L R U P Y) : crossing p B m E' := by
  intro n x hx e he
  obtain ⟨y,W,w,hu,_⟩ := F.layer.correction n hx
  have f := (h.bounds n x hx y W w hu e he).1
  exact ⟨f.hit,f.transverse⟩

end FoldExit.Inner
