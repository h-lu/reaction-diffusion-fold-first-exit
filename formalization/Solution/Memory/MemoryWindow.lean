module

public import Solution.Memory.PositiveSignal

@[expose] public section

/-! # From actual first corrections to the strict sign of the third time difference -/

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

structure MemoryWindow (A : OperatorWindow ip) (b : ℝ) : Prop where
  field : travel ip.rp.fc.fb.gp.C_v b ≤ 1
  finite : travel (2*A.linear) b ≤ 1
  signal : ∀ H : LinearFeedback p, ∀ I : Pulse H A, I.b = b →
    0 < Av p 0 (buildChart ip.rp.fc 0) I.z I.h

lemma memory_window (A : OperatorWindow ip) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), MemoryWindow A b := by
  have he : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ H : LinearFeedback p, ∀ I : Pulse H A, I.b = b →
      0 < Av p 0 (buildChart ip.rp.fc 0) I.z I.h := by
    by_cases h : LinearFeedback p
    · filter_upwards [pulse_positive h A] with b hb H I hi
      exact hb I hi
    exact Eventually.of_forall fun _ H => (h H).elim
  filter_upwards [(travel_limit ip.rp.fc.fb.gp.C_v).eventually_le_const zero_lt_one,
    (travel_limit (2*A.linear)).eventually_le_const zero_lt_one,he] with b h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

lemma MemoryWindow.distinct (hw : MemoryWindow A B.b) (H : LinearFeedback p)
    (L : LayerBox ip B m E) (hc : center p B.b ∈ Ioo (-(2*Real.sqrt B.b)) (-(Real.sqrt B.b/2)))
    (h : SignalPair p B m x x' a s) (hx : x ∈ ball p B) (hx' : x' ∈ ball p B)
    (hu : selected ip B m 0 x u) (hu' : selected ip B m 0 x' u') : u.1 < u'.1 := by
  obtain ⟨y,W,w,y',W',w',hy,hy',hn,he⟩ := selected_time hu hu' h.common
  let z := contact p 0 m x
  have R := (L.window.entry 0 x hx (E/2) ⟨half_pos L.window.hE,half_lt_self L.window.hE⟩).red
  have ht := right_mem_Icc.mpr R.red.1.le
  have hf := R.field _ ht
  have hq : Q (down p x.2) = s • first := by
    rw [Q,(avg_down H.order x.2).trans hx.1,h.level,add_sub_cancel_left]
  have hb := contact_transport H L hx hw.field
  dsimp only at hb
  rw [hq] at hb
  have hp : 0 < Av p 0 (buildChart ip.rp.fc 0) z (w-w') := by
    let I : Pulse H A := ⟨B.b,a,s,z,recordDiff p m x x' y y',w-w',h.fast,h.slow,h.slowSize,hc,
      ⟨R.red.1,R.hi⟩,(reduced_avg R.red ht).trans (congrArg (· - z.T) ((avg_down H.order x.2).trans hx.1)),
      hf.graph_radius,hf.lower.1.2.2,gap_avg L hx h.common H hy hy',
      initial_signal H L (by linarith only [hc.2]) h hx hx' hy hy',
      finite_transport L hx h.common hw.finite hy hy',hb⟩
    exact hw.signal H I rfl
  exact sub_neg.mp (he.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos hp) hn))

end FoldExit.Memory
