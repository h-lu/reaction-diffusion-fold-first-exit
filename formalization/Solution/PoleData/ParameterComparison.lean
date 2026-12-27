module

public import Solution.PoleData.PositiveLogs

@[expose] public section

/-! # Uniform comparison of pole limits by their scalar data -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.PoleData
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp FoldExit.CoeffError
open MeasureTheory
variable {q q' : ScalarData} {k μ t s r c m d b A C M K L x y : ℝ}
variable {ι : Type} {s₀ a₁ a₂ b₁ b₂ : ι → ℝ} {Q Q' : ι → ScalarData}

structure Related (s : ι → ℝ) (Q Q' : ι → ScalarData) : Prop where
  fold : positivePair s (fun i => (Q i).k) (fun i => (Q' i).k)
  speed : positivePair s (fun i => (Q i).ν) (fun i => (Q' i).ν)
  cubic : paired s (fun i => (Q i).c) (fun i => (Q' i).c)
  mixed : paired s (fun i => (Q i).m) (fun i => (Q' i).m)
  tangent : paired s (fun i => (Q i).d) (fun i => (Q' i).d)
  datum : paired s (fun i => (Q i).b) (fun i => (Q' i).b)
  stable : paired s (fun i => (Q i).χ) (fun i => (Q' i).χ)

lemma Related.frequency (h : Related s₀ Q Q') :
    positivePair s₀ (fun i => PoleData.frequency (Q i)) (fun i => PoleData.frequency (Q' i)) :=
  (h.fold.mul h.speed).root

lemma Related.offset (h : Related s₀ Q Q') :
    paired s₀ (fun i => constantMode (Q i)) (fun i => constantMode (Q' i)) :=
  (h.datum.add h.stable).sub (((paired.constant h.datum.nn ((1:ℝ)/4)).mul
    (logs h.frequency)).mul (h.tangent.div h.fold))

lemma Related.power (h : Related s₀ Q Q') :
    paired s₀ (fun i => cubicScale (Q i)) (fun i => cubicScale (Q' i)) := by
  have hr := h.frequency.bounds.div h.fold
  simp only [cubicScale,slopeRatio,pow_succ,pow_zero,one_mul]
  exact h.cubic.mul ((hr.mul hr).mul hr)

lemma Related.logRatio (h : Related s₀ Q Q') :
    paired s₀ (fun i => Real.log (slopeRatio (Q i))) (fun i => Real.log (slopeRatio (Q' i))) := by
  obtain ⟨A,hA,ha⟩ := h.frequency.lower
  obtain ⟨C,hC,hc⟩ := h.fold.lower
  exact ((logs h.frequency).sub (logs h.fold)).congr (fun i =>
    (Real.log_div (hA.trans_le (ha i).1).ne' (hC.trans_le (hc i).1).ne').symm)
    (fun i => (Real.log_div (hA.trans_le (ha i).2).ne' (hC.trans_le (hc i).2).ne').symm)

lemma Related.compare (h : Related s₀ Q Q') (u : Modes) :
    paired s₀ (fun i => formula u (Q i)) (fun i => formula u (Q' i)) := by
  have hc := fun x : ℝ => paired.constant h.datum.nn x
  have he := (((h.power.mul (hc u.cube)).add
    ((h.mixed.div h.fold).mul (hc u.time))).add
    ((h.tangent.div h.fold).mul (hc u.log))).add (h.offset.mul (hc u.source))
  exact ((h.fold.bounds.div (cube h.frequency)).mul he).add
    ((h.cubic.div h.fold.square).mul h.logRatio)

theorem Related.limits (h : Related s₀ Q Q') (ha : ∀ i, (Q i).poleLimit (a₁ i))
    (hb : ∀ i, (Q' i).poleLimit (a₂ i)) : paired s₀ a₁ a₂ := by
  obtain ⟨u⟩ := modes_exist
  obtain ⟨A,hA,h₁⟩ := h.fold.lower
  obtain ⟨C,hC,h₂⟩ := h.speed.lower
  exact (h.compare u).congr
    (fun i => (constant_formula u (hA.trans_le (h₁ i).1) (hC.trans_le (h₂ i).1) (ha i)).symm)
    (fun i => (constant_formula u (hA.trans_le (h₁ i).2) (hC.trans_le (h₂ i).2) (hb i)).symm)

end FoldExit.PoleData
