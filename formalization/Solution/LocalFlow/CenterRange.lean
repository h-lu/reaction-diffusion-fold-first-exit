module

public import Solution.LocalFlow.NearEntrance

public section

/-! # The scalar neighborhood covers each interpolating segment -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.LocalFlow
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
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}

lemma center_range (H : IncomingBox ip B m E D S J q₀) (hR : Region ip R)
    (hh : 1 ≤ p.h) (hr : 0 ≤ B.r) (hd : 0 ≤ B.δ) :
    Range p R ip.R_inc 0 (flat (center p B.b)) (flat B.b) := by
  let x : Input := (flat (center p B.b),flat B.b)
  have hx : x ∈ ball p B :=
    ⟨avg_flat _,by simpa only [x,sub_self,norm_zero] using hr,
      by simpa only [x,sub_self,norm_zero] using hd⟩
  have hy := H.entry 0 x hx (E/2) ⟨half_pos H.hE,half_lt_self H.hE⟩
  have h := hy.small_fields 0 (left_mem_Icc.mpr hy.stopped.pos.le)
  obtain ⟨hu,hv⟩ := hy.stopped.mild le_rfl
  rw [hu.1,hv.1,proj_zero,proj_zero] at h
  simp only [x,down_flat hh] at h
  exact ⟨hR.cover,by rw [abs_zero]; exact hR.pos.le,h.1.le,h.2.le⟩

lemma mix_near (h : nearCenter p b k w y δ) (h' : nearCenter p b k w' y' δ)
    (hs : s ∈ Icc (0:ℝ) 1) : nearCenter p b k (mix w w' s) (mix y y' s) δ := by
  have he (u v z : X) : mix u v s - z = mix (u-z) (v-z) s := by
    unfold mix
    module
  rw [nearCenter,he,he]
  exact ⟨mix_sob h.fast h'.fast hs,mix_sob h.slow h'.slow hs⟩

lemma scalar_radius (hL : 0 < p.L) {P : ℝ × ℝ → Prop}
    (h : ∀ᶠ z in 𝓝 (Entry.point p b), P z) :
    ∃ δ > (0:ℝ), ∀ {w y w' y' : X} {k : ℕ}, nearCenter p b k w y δ →
      nearCenter p b k w' y' δ → onSegment p w y w' y' P := by
  obtain ⟨a,ha,hh⟩ := Metric.mem_nhds_iff.mp h
  have hd : 0 < 1+embedding p := add_pos_of_pos_of_nonneg one_pos (embedding_nn p)
  let δ := a/(1+embedding p)
  have hδ : 0 < δ := div_pos ha hd
  have he : (1+embedding p)*δ = a := mul_div_cancel₀ _ hd.ne'
  have hb (v : X) (c : ℝ) (hv : ‖v-flat c‖ ≤ δ) (x : ℝ) : dist (value p v x) c < a := by
    rw [Real.dist_eq,← Spectral.value_flat p c x,← value_sub' hL]
    refine (value_abs_le hL _ _).trans_lt ?_
    change embedding p * ‖v-flat c‖ < a
    linarith only [he,hδ,mul_le_mul_of_nonneg_left hv (embedding_nn p)]
  refine ⟨δ,hδ,?_⟩
  intro w y w' y' k hw hw' s hs x _
  have hu := mix_near hw hw' hs
  apply hh
  rw [Metric.mem_ball,Prod.dist_eq]
  exact max_lt (hb _ _ hu.fast.norm x) (hb _ _ hu.slow.norm x)

lemma near_mono (h : nearCenter p b k w y δ) (hd : δ ≤ a) : nearCenter p b k w y a :=
  Fields.mono h hd

end FoldExit.LocalFlow
