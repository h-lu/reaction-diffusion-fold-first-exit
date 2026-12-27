module

public import Solution.Crossing.PoleInterval

public section

/-! # A uniform slow displacement at inner time minus one -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Crossing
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
variable {Q : PassageBox ip B m E}
variable {N₀ R₀ : ℝ}

lemma reference_slow (Q : PassageBox ip B m E) (hh : 1 ≤ p.h)
    (G₀ : SpatialWindow ip) (H : OperatorWindow ip) :
    ∃ D₁ > (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n, ∀ x ∈ ball p B,
      let z := contact p n m x
      let r := m.run n e x
      ‖r.v (fastTime z e (-1))-z.v‖ ≤ D₁*η e^2 := by
  obtain ⟨F,hf,d,hd,ha⟩ := Q.inner_window hh G₀ H Q.layer.window.hE 1 one_pos 1 one_pos
  have hm := Q.path.pos
  obtain ⟨K,_,C,_,hb⟩ := Q.arrival hh G₀ H
  refine ⟨F+1*Q.M,by positivity,?_⟩
  filter_upwards [hb,Ioo_mem_nhdsGT hd.1] with e he he' n x hx
  obtain ⟨y,T,w,hw,_⟩ := Q.layer.correction n hx
  have hr := he n x hx y T w hw
  have hp : 0 < pole ip n (contact p n m x) := hr.estimates.coeff.delay
  have ht := ha n x hx _ he'
  dsimp only at ht
  rw [Q.layer.window.graph] at ht
  have hs : -1 ∈ Icc (-1) (pole ip n (contact p n m x)-1) :=
    ⟨le_rfl,by linarith only [hp]⟩
  exact compact_displacement he'.1 (s := -1) (L := 1) (by norm_num)
    (Q.path.terminal hr.red hr.hb.1) (ht _ hs).2.2 hf.le

lemma sufficient_offset (C : ℝ) : ∃ Y ≥ (1:ℝ), C ≤ Y^2/16 := by
  refine ⟨1+16*|C|,le_add_of_nonneg_right (by positivity),?_⟩
  nlinarith only [le_abs_self C,abs_nonneg C,sq_nonneg |C|]

end FoldExit.Crossing
