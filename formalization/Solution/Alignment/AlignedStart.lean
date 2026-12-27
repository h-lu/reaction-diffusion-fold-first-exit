module

public import Solution.Alignment.MatchedEstimate

@[expose] public section

/-! # The common starting mean and uniform bounds on the initial differences -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Alignment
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
open FoldExit.Crossing
variable {u₀ v₀ f g₀ Z : X} {N₀ R₀ : ℝ}
variable {o : ℝ → ℝ} {s' t' : ℝ} {m₀ : ℕ}
variable {w₀ F₀ F₁ G₁ G₂ U₁ U₂ V₁ V₂ : X}
variable {γ A₀ : ℝ} {u₁ v₁ : ℝ → X} {z₀ : ℝ → ℝ}

structure Prepared (P : Paths h l e σ) (δ K Y L : ℝ) : Prop extends Switch P δ K where
  runArc : Arc p B P.n e P.run (joinAt P δ) δ Y
  fullArc : Arc p B 0 e P.full (joinAt P δ) δ Y
  control : forceControl P L
  one : 1 ≤ L
  coeff : μ p 1/4 ≤ L
  close : 16*K*σ ≤ δ/8*η e^2

def initialCost (K Y : ℝ) := max (5*K) (max (32*Y*K+K) (16*K))

lemma initial_pos (hk : 0 < K) (Y : ℝ) : 0 < initialCost K Y :=
  lt_of_lt_of_le (by positivity : 0 < 5*K) (le_max_left _ _)

structure StartData (P : Paths h l e σ) (δ K Y L T : ℝ) (o : ℝ → ℝ) : Prop
    extends Linked P δ Y L T o where
  elapsed : e*(T-joinAt P δ) ≤ 16*K*σ
  duration : η e*(P.run.t-T) ∈ Icc (δ/8) (radius+2)
  fast : ‖matchedU P o T‖ ≤ initialCost K Y*σ/η e
  slow : ‖matchedV P o T‖ ≤ initialCost K Y*σ
  cost : |timeGap e o T| ≤ initialCost K Y*σ

lemma triangle {d₁ d₂ d₃ : ℝ} (hu : ‖u-v‖ ≤ d₁) (hv : ‖v-w‖ ≤ d₂)
    (hw : ‖y-w‖ ≤ d₃) : ‖u-y‖ ≤ d₁+d₂+d₃ := by
  rw [norm_sub_rev] at hw
  exact (norm_sub_le_norm_sub_add_norm_sub _ w _).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ v _).trans (add_le_add hu hv)) hw)

lemma Prepared.start (q : Prepared P δ K Y L) :
    ∃ T o, StartData P δ K Y L T o := by
  let s := joinAt P δ
  let a := mean P.run s
  let b := mean P.full s
  have h₀ := q.runArc
  have h₁ := q.fullArc
  have ht : max a b ≤ B.ρ :=
    max_le (h₀.forward (left_mem_Icc.mpr h₀.time.le)).2 (h₁.forward (left_mem_Icc.mpr h₁.time.le)).2
  have hx : |a-b| ≤ K*(σ/η e) := q.mean
  have hf : max a b-a ≤ K*(σ/η e) := by
    rw [← max_sub_sub_right,sub_self]
    exact max_le ((abs_nonneg _).trans hx) (by linarith only [(abs_le.mp hx).1])
  have hg : max a b-b ≤ K*(σ/η e) := by
    rw [← max_sub_sub_right,sub_self]
    exact max_le (le_trans (le_abs_self _) hx) ((abs_nonneg _).trans hx)
  obtain ⟨T,ht₁,he₁,hl,hc,hu,hv⟩ := h₀.advance ⟨le_max_left _ _,ht⟩ hf q.close
  obtain ⟨T',ht₂,he₂,_,hc',hu',hv'⟩ := h₁.advance ⟨le_max_right _ _,ht⟩ hg q.close
  obtain ⟨o,ho,he⟩ := match_clock h₀ h₁ ht₁ ht₂ (he₁.trans he₂.symm)
  have hi := (q.past.now q.since).1
  refine ⟨T,o,⟨h₀,h₁,q.since,ht₁,ho,q.control,q.one,q.coeff⟩,hc,⟨hl,?_⟩,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left ht₁.1 _)
      (eta_positive P.param.1).le).trans h₀.duration.2
  · rw [matchedU,he]
    exact (triangle hu hi hu').trans ((le_of_eq (by ring :
      _ = 5*K*σ/η e)).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) P.pos.le) (eta_positive P.param.1).le))
  · rw [matchedV,he]
    exact (triangle hv q.slow hv').trans ((le_of_eq (by ring :
      _ = (32*Y*K+K)*σ)).trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_right (le_max_left _ _)) P.pos.le))
  rw [timeGap,he]
  refine le_trans (b := 16*K*σ) ?_ (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_right _ _)) P.pos.le)
  exact abs_le.mpr ⟨by linarith only [hc',mul_le_mul_of_nonneg_left ht₁.1 P.param.1.le],
    by linarith only [hc,mul_le_mul_of_nonneg_left ht₂.1 P.param.1.le]⟩

end FoldExit.Alignment
