module

public import Solution.Inner.FieldIncrement

@[expose] public section

/-! # Matching the renormalized slow field at the start of the last segment -/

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

def slowIntegral (p : Model) (n : ℕ) (g : Chart) (z : Contact) :=
  accumulated (slowDensity (frozenSpeed p n g z) (frozenDiff p n g z)
    (κ p n g z) (psi p n g z))

def fieldResidue (p : Model) (n : ℕ) (g : Chart) (z : Contact) (w : X) (r : Run)
    (e t : ℝ) := r.v t-z.v-fieldTrial p n g z r w e (e*t) -
      (e*ell e) • ((2*κ p n g z)⁻¹ • psi p n g z)

lemma field_residue_eq (he : 0 < e) :
    fieldResidue p n g z w r e t =
    r.v t-z.v-(e*t-z.T) • z.V-e • fieldValue p n g z w (offset g z r t) -
      (e*ell e) • ((2*κ p n g z)⁻¹ • psi p n g z) := by
  rw [fieldResidue,fieldTrial,mul_div_cancel_left₀ _ he.ne',sub_add_eq_sub_sub]

lemma field_start {fc : FoldChartParams p} (he : 0 < e) :
    let g := buildChart fc n
    let b := offset g z r t
    let q := ScalarData.ofContact fc n z w
    fieldResidue p n g z w r e t =
      r.v t-z.v-(e*t-z.T) • z.V-e • (w+q.slowLog e b • psi p n g z) -
        e • slowIntegral p n g z b := by
  intro g b q
  rw [field_residue_eq he]
  change r.v t-z.v-(e*t-z.T) • z.V-e •
    (w-(Real.log (q.normalization/q.k)/q.k) • psi p n g z+
      ((Real.log b/q.k) • psi p n g z+slowIntegral p n g z b)) -
      (e*ell e) • ((2*q.k)⁻¹ • psi p n g z) = _
  rw [ScalarData.slowLog,div_eq_mul_inv (ell e)]
  module

def fieldIntegralCost (A : OperatorWindow ip) (N P : ℝ) :=
  slowDensityCost N (sourceCost A P) (A.Gbound*(5/4))

def initialFieldCost (A : OperatorWindow ip) (K C L N P : ℝ) :=
  fieldMatchCost K C L (A.Gbound*(5/4))+8*fieldIntegralCost A N P

lemma Flight.field_entry (h : Flight S J q₀ n e x z r H A a M w K C L R U N)
    (hP : GraphRemainder ip P) :
    let g := buildChart ip.rp.fc n
    let t := flightStart ip n z w e a
    ‖fieldResidue p n g z w r e t‖ ≤ initialFieldCost A K C L N P*e*a^6 := by
  intro g t
  have he := h.he.1
  have hf := h.frozen hP
  have hb := (h.active (left_mem_Icc.mpr h.reached.le)).1
  have hp := hP.pos
  have hn := zero_lt_one.trans_le h.rates.one
  have hg := A.hG
  have hv : 0 ≤ fieldIntegralCost A N P := by
    unfold fieldIntegralCost slowDensityCost sourceCost
    positivity
  have hh : ‖slowIntegral p n g z (offset g z r t)‖ ≤ fieldIntegralCost A N P*(8*a^6) :=
    (hf.slow.size (Ioc_subset_Icc_self hb)).trans (mul_le_mul_of_nonneg_left
      (h.offset_bounds.2.trans (mul_le_mul_of_nonneg_left (h.powers.order (by decide : 6 ≤ 16))
        (by norm_num))) hv)
  unfold g
  rw [field_start he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
  exact (add_le_add h.field_match (mul_le_mul_of_nonneg_left hh he.le)).trans_eq
    (by unfold initialFieldCost; ring)

end FoldExit.Inner
