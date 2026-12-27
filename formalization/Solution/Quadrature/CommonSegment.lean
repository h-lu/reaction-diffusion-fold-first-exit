module

public import Solution.Quadrature.FrozenWindow

@[expose] public section

/-! # Common range of displacements and the moving right endpoint -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Quadrature
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph FoldExit.CoeffError FoldExit.AiryAsymp
open FoldExit.LocalFlow FoldExit.Dual
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E E' θ t s T L c r δ σ d D ε a : ℝ} {x : Input}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
  {f : ℕ → Input → Exit}
open FoldExit.Convolution MeasureTheory
variable {φ : Reaction} {u' v' w' y' : X} {g : Chart} {U V P Z Z' : ℝ → X}
  {α γ τ β₀ : ℝ}
open FoldExit.Correction
variable {H : Patch h}
variable {P' : ℝ → X}
variable {F G W : ℝ → ℝ} {d₁ d₂ ξ β : ℝ}
open FoldExit.Remaining
variable {err : Moment h a → ℝ}
variable {Y Y' : Moment h a → ℕ → X} {g₁ g₂ : Moment h a → ℕ → ℝ}
variable {i : Trial h}
open FoldExit.Resolvent
variable {Q : Selection h f} {F₀ : Upper.Context h}
open FoldExit.FiniteValue
variable {d₀ : RangeData h}
variable {z : Contact} {ι : Type} {D' : Type} [NormedAddCommGroup D']
  {U₁ U₂ : Test d₀ → X}
variable {s₀ : ι → ℝ} {V₁ V₂ Y₁ Y₂ : ι → X} {c₁ c₂ : ι → ℝ}
open FoldExit.ExitData FoldExit.AiryPole
open FoldExit.PoleData
variable {D₁ D₂ : ℝ → ℝ}
variable {J : Bounds d₀}

lemma Bounds.positive (J : Bounds d₀) (z : Test d₀) (k : ℕ) : 0 < width z k :=
  (half_pos h.H.hρ).trans_le (J.extent z k).1

def common (z : Test d₀) := min (width z z.n) (width z 0)

lemma common_le (z : Test d₀) (hk : z.active k) : common z ≤ width z k := by
  rcases hk with rfl|rfl
  · exact min_le_left _ _
  exact min_le_right _ _

lemma Bounds.common_pos (J : Bounds d₀) (z : Test d₀) : 0 < common z :=
  lt_min (J.positive _ _) (J.positive _ _)

lemma mean_pair (h : Setup ip B m E b θ I) :
    paired Trial.precision (fun i : Trial h => meanAt ip i.n (i.z i.n))
      (fun i => meanAt ip 0 (i.z 0)) := by
  obtain ⟨d⟩ := clocks_exist h
  obtain ⟨C,hC,hb⟩ := (sample_inputs h (p.h+1)).close
  refine d.compare (u := fun z => meanAt ip z.n z.z) (v := fun z => meanAt ip 0 z.z')
    ⟨C,hC,?_⟩
  intro i
  exact ⟨(norm_fst_le _).trans (hb i).1,(norm_fst_le _).trans (hb i).2.1,
    (norm_fst_le _).trans (hb i).2.2⟩

lemma width_fine (d₀ : RangeData h) :
    paired (fun z : Test d₀ => z.precision) (fun z => width z z.n) (fun z => width z 0) := by
  have hm := mean_pair h
  exact restrict_pair ((paired.constant hm.nn B.ρ).sub hm) Test.toTrial one_pos
    fun z => by rw [one_mul]

lemma width_pair (J : Bounds d₀) :
    positivePair Test.rate (fun z : Test d₀ => width z z.n) (fun z => width z 0) := by
  refine ⟨restrict_pair (width_fine d₀) id one_pos ?_,B.ρ/2,half_pos h.H.hρ,
    fun z => ⟨(J.extent _ _).1,(J.extent _ _).1⟩⟩
  intro z
  rw [one_mul]
  exact fine_le p z.n

structure Point (d₀ : RangeData h) where
  z : Test d₀
  x : ℝ
  inside : x ∈ Icc 0 (common z)

abbrev Point.rank (u : Point d₀) := u.z.n
abbrev Point.precision (u : Point d₀) := u.z.precision
abbrev Point.coord (u : Point d₀) (k : ℕ) := mean u.z k+u.x
abbrev Point.slow (u : Point d₀) (k : ℕ) := (stage u.z k).v

lemma Point.frame (u : Point d₀) (J : Bounds d₀) (hk : u.z.active k) :
    Frame ip k (stage u.z k) (u.coord k) :=
  J.frames u.z k _ ⟨u.inside.1,u.inside.2.trans (common_le u.z hk)⟩

end FoldExit.Quadrature
