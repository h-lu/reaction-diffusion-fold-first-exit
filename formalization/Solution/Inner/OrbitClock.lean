module

public import Solution.Inner.FlightSpeed

@[expose] public section

/-! # The time map evaluated on the prescribed frozen orbit -/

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

structure Orbit (p : Model) (n : ℕ) (g : Chart) (z : Contact) (B : Box) (o : ℝ → ℝ) : Prop where
  final : o 0 = B.ρ
  limit : Tendsto o atBot (𝓝 (critical g z))
  dynamics : ∀ t ≤ 0, o t ∈ Ioc (critical g z) B.ρ ∧
    HasDerivWithinAt o (speed p n g (o t) z.v) (Iic 0) t

lemma Orbit.continuous (h : Orbit p n g z B o) : ContinuousOn o (Iic 0) :=
  fun _ ht => (h.dynamics _ ht).2.continuousWithinAt

lemma Orbit.maps (h : Orbit p n g z B o) : MapsTo o (Iic 0) (Icc (critical g z) B.ρ) :=
  fun _ ht => Ioc_subset_Icc_self (h.dynamics _ ht).1

lemma Orbit.gap (h : Orbit p n g z B o) (ht : t ≤ 0) :
    o t-critical g z ∈ Ioc 0 (lastGap g z B) :=
  ⟨sub_pos.mpr (h.dynamics _ ht).1.1,sub_le_sub (h.dynamics _ ht).1.2 le_rfl⟩

lemma Orbit.clock (h : Orbit p n g z B o)
    (hf : FrozenEstimates (frozenSpeed p n g z) G₀ k c ψ (lastGap g z B) N P Q)
    (ht : t ≤ 0) :
    timeMap (frozenSpeed p n g z) k c (o t-critical g z) -
      timeMap (frozenSpeed p n g z) k c (lastGap g z B) = t := by
  let f := frozenSpeed p n g z
  let u := fun s => timeMap f k c (o s-critical g z)-s
  have hd : ∀ s ≤ 0, HasDerivWithinAt u 0 (Iic 0) s := by
    intro s hs
    have hh := (h.dynamics s hs).2.sub_const (critical g z)
    have he : speed p n g (o s) z.v=f (o s-critical g z) := by
      unfold f frozenSpeed
      rw [add_sub_cancel]
    rw [he] at hh
    have hv := (timeMap_deriv hf.time hf.kpos (h.gap hs)).comp_hasDerivWithinAt s hh
    refine (hv.sub (hasDerivAt_id' s).hasDerivWithinAt).congr_deriv ?_
    exact sub_eq_zero.mpr (inv_mul_cancel₀ (hf.pos (h.gap hs)).ne')
  have hc : ContinuousOn u (Icc t 0) :=
    fun _ hs => (hd _ hs.2).continuousWithinAt.mono Icc_subset_Iic_self
  have hv := left_estimate ht (le_refl (0:ℝ)) hc (fun s hs =>
    ⟨_,(hd s hs.2.le).mono (Iic_subset_Iic.mpr hs.2.le),norm_zero.le⟩)
  have he : u 0=u t := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using hv))
  unfold u f at he
  rw [h.final,sub_zero] at he
  unfold lastGap
  linarith only [he]

end FoldExit.Inner
