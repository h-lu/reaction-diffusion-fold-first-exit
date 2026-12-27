module

public import Solution.Wave.PulseWeight

public section

/-! # Separation on each interval with positive left endpoint -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Wave
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Observation FoldExit.Estimate MeasureTheory
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t s T C c K E : ℝ} {n k : ℕ} {x y : Input} {m : Family} {z z' : Contact}
    {r r' : Run} {v w : X} {u u' f g : ℝ → X} {d : ℝ → ℝ}
variable {R L M a b δ α l σ : ℝ} {u₀ v₀ : X}
variable {A : ℝ}
open FoldExit.Inner

open FoldExit.Accuracy

lemma slow_clock (h : Entry S J q₀ n e x z r) (ha : 0 < a) (he : a ≤ e) :
    r.t ≤ 2*B.b/a := (le_div_iff₀' ha).mpr
  ((mul_le_mul_of_nonneg_right he h.stopped.pos.le).trans h.stopped.time)

lemma pulse_separation (hh : 1 ≤ p.h) (W : WorkingWindow ip R M)
    (H : IncomingBox ip B m E D S J q₀) (hu : realizes p B m E)
    (hr : 0 < B.r) (hd : 0 ≤ B.δ) (hR : E ≤ R) (hE : E ≤ 1) (ha : 0 < a)
    (hk : 0 < k) (he : e ∈ Ico a E) (hT : 2*B.b/a ≤ T)
    (hl : rankFloor ip B M T ≤ μ p k) (d : ℕ) :
    pairBound p B m d k e (a * (scaleFactor M T*(B.r^2/2)) / fastMax ip) := by
  let x := datum p B k B.r
  let y := datum p B k 0
  have hx : x ∈ ball p B := datum_mem _ _ ⟨hr.le,le_rfl⟩ hd
  have hy : y ∈ ball p B := datum_mem _ _ ⟨le_rfl,hr.le⟩ hd
  have he' : e ∈ Ioo 0 E := ⟨ha.trans_le he.1,he.2⟩
  have he1 := he.2.le.trans hE
  have h := H.entry 0 x hx e he'
  have h' := H.entry 0 y hy e he'
  obtain ⟨hi,hw⟩ := datum_pulse hh hk hr.le h
  obtain ⟨hi',hw'⟩ := datum_pulse hh hk le_rfl h'
  rw [mul_zero] at hw'
  have h0 := pulse_clock W h h' (he.2.trans_le hR) he1 hw hw' rfl
    ((slow_clock h ha he.1).trans hT) (mul_pos (tail_pos p k 0) hr)
    (hi.trans hi'.symm) (hi.trans_lt (center_neg H)).le
    (realized hu hx he' 0).2.1 (realized hu hy he' 0).2.1 hl
  have hf := (mul_le_mul_of_nonneg_left (pulse_weight ip.rp.fc.fb.hL hk B.r d he1)
    (scaleFactor_pos M T).le).trans h0
  refine ⟨x,hx,y,hy,datum_same hh hk _ _ _,?_⟩
  change _ ≤ |e*(m.run 0 e x).t - e*(m.run 0 e y).t|
  rw [← mul_sub,abs_mul,abs_of_pos he'.1,div_mul_eq_mul_div,div_le_iff₀ (fastMax_pos ip),
    mul_assoc a,mul_assoc (scaleFactor M T),mul_assoc e,mul_comm _ (fastMax ip)]
  exact mul_le_mul_of_nonneg_left hf ha.le |>.trans
    (mul_le_mul_of_nonneg_right he.1 (mul_nonneg (fastMax_pos _).le (abs_nonneg _)))

theorem positive_interval (hh : 1 ≤ p.h) (W : WorkingWindow ip R M)
    (H : IncomingBox ip B m E D S J q₀) (hu : realizes p B m E)
    (hr : 0 < B.r) (hd : 0 ≤ B.δ) (hR : E ≤ R) (hE : E ≤ 1) (d : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ c > (0:ℝ), ∃ N > (0:ℕ), ∀ n ≥ N, ∀ e ∈ Ico a E, pairBound p B m d n e c := by
  let T := 2*B.b/a
  obtain ⟨N,hN,hn⟩ := mu_large ip.rp.fc.fb.hL (rankFloor ip B M T)
  refine ⟨a * (scaleFactor M T*(B.r^2/2)) / fastMax ip,
    div_pos (mul_pos ha (mul_pos (scaleFactor_pos _ _) (by positivity))) (fastMax_pos _),
    N,hN,fun n hn' e he => ?_⟩
  exact pulse_separation hh W H hu hr hd hR hE ha (hN.trans_le hn') he le_rfl (hn n hn') d

theorem independent_lower (hh : 1 ≤ p.h) (W : WorkingWindow ip R M)
    (H : IncomingBox ip B m E D S J q₀) (hu : realizes p B m E)
    (hr : 0 < B.r) (hd : 0 ≤ B.δ) (hR : E ≤ R) (hE : E ≤ 1) {d : ℕ} (hp : localPairs p B m d) :
    ∃ c > (0:ℝ), ∃ N > (0:ℕ), ∀ n ≥ N, ∀ e ∈ Ioo 0 E, pairBound p B m d n e c :=
  common_lower hp (positive_interval hh W H hu hr hd hR hE d)

end FoldExit.Wave
