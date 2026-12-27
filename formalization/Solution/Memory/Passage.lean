module

public import Solution.Memory.MemoryWindow

public section

/-! # Uniform passage, including the dependence of the actual third coefficient on the fast datum -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Memory
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ} {g : Chart}
    {z : Contact} {x x' : Input} {u u' : Exit} {v w w' : X} {E : ℝ} {F₀ : PassageBox ip B m E}
variable {a b s t r T d c K L M δ ε : ℝ} {y y' W W' : ℝ → X} {ξ ξ' h i : X}
    {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ} {A : OperatorWindow ip}
variable {fc : FoldChartParams p} {U : ℝ} {j : ℕ}
variable {H : LinearFeedback p} {ι : Type} {l : Filter ι}

lemma MemoryWindow.example_on_subball (hw : MemoryWindow A B.b) (ha : admissible p)
    (L : LayerBox ip B m E) (hc : center p B.b ∈ Ioo (-(2*Real.sqrt B.b)) (-(Real.sqrt B.b/2)))
    {coeff : ℕ → Input → Exit} (hu : ∀ n, ∀ x ∈ ball p B, selected ip B m n x (coeff n x))
    (hr : r ∈ Ioc 0 B.r) (hd : δ ∈ Ioc 0 B.δ) :
    memoryExample p ⟨B.b,B.ρ,r,δ⟩ coeff := by
  rintro ⟨h₀,h₁⟩
  have H : LinearFeedback p := ⟨ha.1,ha.2.1,h₀,h₁⟩
  obtain ⟨x,hx,x',hx',a,s,h⟩ := signal_pair L H.order hr.1 hd.1
  have hy := subball hr.2 hd.2 hx
  have hy' := subball hr.2 hd.2 hx'
  exact ⟨x,hx,x',hx',h.common,h.different,
    (hw.distinct H L hc h hy hy' (hu 0 x hy) (hu 0 x' hy')).ne⟩

theorem uniform_passage (ha : admissible p) : small p (passage p) := by
  obtain ⟨ip,A,H,hai,l,hl,h⟩ := passage_box ha
  obtain ⟨d,hd,hw⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hl).mp (memory_window A)
  refine ⟨min l d,lt_min hl hd,?_⟩
  intro b hb ρ hρ
  obtain ⟨hs,hc,r₀,hr,δ₀,hδ,E,he,hf⟩ := h b ⟨hb.1,hb.2.trans_le (min_le_left _ _)⟩
    ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨m,⟨P⟩⟩ := hf r₀ ⟨hr,le_rfl⟩ δ₀ ⟨hδ,le_rfl⟩
  obtain ⟨E',he',coeff,hsel,hu⟩ := P.full ha.2.1 H A
  refine ⟨hs,hc,r₀,hr,δ₀,hδ,E',⟨he'.1,he'.2.trans_lt he.2⟩,?_⟩
  intro r' hr' δ hδ'
  have hmem : MemoryWindow A b := hw (show b ∈ Ioo 0 d from ⟨hb.1,hb.2.trans_le (min_le_right _ _)⟩)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hu r' hr'.2 δ hδ'.2
  exact ⟨m,standardAiry,coeff,h₀,hai,h₁,h₂,h₃,
    hmem.example_on_subball ha P.layer hc hsel hr' hδ'⟩

end FoldExit.Memory
