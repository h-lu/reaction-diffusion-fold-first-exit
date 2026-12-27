module

public import Solution.Inner.WindowBounds

public section

/-! # Common parameter cutoff for the stopped windows -/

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

theorem PassageBox.window {m : Family} {E : ℝ} (P : PassageBox ip B m E)
    (hh : 1 ≤ p.h) (H : SpatialWindow ip) (A : OperatorWindow ip) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n, ∀ x ∈ ball p B,
      Window P.layer.S P.layer.J P.layer.q₀ n e x (contact p n m x) (m.run n e x)
        H A (unitOf e) P.M := by
  let L := P.layer
  let R := trackingCut L.S L.J B.ρ
  have hb := L.window.hb.1
  have ht : Tendsto (fun e => R*η e) (𝓝[>] 0) (𝓝 0) := by
    simpa using eta_at_zero.const_mul R
  filter_upwards [scale_eventually,overlap_small R hb,Ioo_mem_nhdsGT L.window.hE,
    Ioo_mem_nhdsGT A.hE,Ioo_mem_nhdsGT H.hE,Ioo_mem_nhdsGT ip.hR_inc_pos,
    Ioo_mem_nhdsGT (show 0 < B.b/8 by positivity),
    eta_at_zero.eventually_lt_const (show 0 < B.b/4 by positivity),
    eta_at_zero.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)]
    with e h hd he ha hs hi he' hη hu hr n x hx
  have hc := L.window.charts n
  rw [L.window.graph] at hc
  obtain ⟨hf,hl⟩ := contact_point L hh n hx
  refine ⟨⟨L.window.entry n x hx e he,hc,ha.2,hs.2.le,hi.2,he'.2.le,hη.le,hu.le,?_⟩,
    P.path,h,hd.2,hd.1,P.margin n x hx,hl,hf⟩
  change R*η e^2 ≤ η e/2
  linarith only [mul_le_mul_of_nonneg_right hr.le (eta_positive h.eps).le]

end FoldExit.Inner
