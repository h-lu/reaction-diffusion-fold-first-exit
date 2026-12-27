module

public import Solution.Alignment.SlowEnergy

@[expose] public section

/-! # The three differential inequalities in finite-rank physical time -/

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

structure Dynamics (p : Model) (e σ K s t : ℝ) (u v : ℝ → X) (z : ℝ → ℝ) : Prop where
  fastCont : ContinuousOn u (Icc s t)
  slowCont : ContinuousOn v (Icc s t)
  timeCont : ContinuousOn z (Icc s t)
  fast : ∀ x ∈ Ioc s t, ∃ d, HasDerivWithinAt u d (Iic x) x ∧
    inner ℝ d (u x) ≤ -(μ p 1/2)*‖u x‖^2 + K*(‖v x‖+σ)*‖u x‖
  slow : ∀ x ∈ Ioc s t, ∃ d, HasDerivWithinAt v d (Iic x) x ∧
    inner ℝ d (v x) ≤ K*η e*(‖u x‖+‖v x‖+σ)*‖v x‖
  time : ∀ x ∈ Ioc s t, ∃ d, HasDerivWithinAt z d (Iic x) x ∧
    |d| ≤ K*η e*(‖u x‖+‖v x‖+σ)

structure Linked (P : Paths h l e σ) (δ Y L T : ℝ) (o : ℝ → ℝ) : Prop where
  finite : Arc p B P.n e P.run (joinAt P δ) δ Y
  full : Arc p B 0 e P.full (joinAt P δ) δ Y
  since : θ/e ≤ joinAt P δ
  start : T ∈ Icc (joinAt P δ) P.run.t
  clock : Clock p P.n 0 e P.run P.full (joinAt P δ) T o
  control : forceControl P L
  one : 1 ≤ L
  coeff : μ p 1/4 ≤ L

def matchedU (P : Paths h l e σ) (o : ℝ → ℝ) (t : ℝ) := P.run.u t-P.full.u (o t)
def matchedV (P : Paths h l e σ) (o : ℝ → ℝ) (t : ℝ) := P.run.v t-P.full.v (o t)
def timeGap (e : ℝ) (o : ℝ → ℝ) (t : ℝ) := e*(t-o t)

lemma Linked.sources (q : Linked P δ Y L T o) (ht : t ∈ Icc T P.run.t) :
    SourcePair p P.n e σ (P.run.u t) (P.run.v t) (P.full.u (o t)) (P.full.v (o t)) L := by
  have hx := q.clock.range ht
  exact q.control t ⟨q.since.trans (q.start.1.trans ht.1),ht.2⟩ _
    ⟨q.since.trans hx.1,hx.2⟩ (q.clock.equal _ ht).symm

lemma Linked.dynamics (q : Linked P δ Y L T o) :
    Dynamics p e σ (energyCost L Y) T P.run.t (matchedU P o) (matchedV P o) (timeGap e o) := by
  have hi := Icc_subset_Icc q.start.1 (le_refl P.run.t)
  have he := P.param.1
  have hη := eta_positive he
  have hu : e ≤ η e := (eta_cube he).symm.le.trans
    (pow_le_of_le_one hη.le (eta_unit P) (by decide))
  have hn := zero_le_one.trans q.one
  obtain ⟨_,h₁,h₂⟩ := energy_cost q.one q.finite.one
  refine ⟨(q.finite.fast.mono hi).sub (q.full.fast.comp q.clock.cont q.clock.range),
    (q.finite.slow.mono hi).sub (q.full.slow.comp q.clock.cont q.clock.range),
    continuousOn_const.mul (continuousOn_id.sub q.clock.cont),?_,?_,?_⟩
  · intro x hx
    have ht := Ioc_subset_Icc_self hx
    have ht' := q.clock.range ht
    obtain ⟨a⟩ := q.finite.velocity x (hi ht)
    obtain ⟨b⟩ := q.full.velocity _ ht'
    have hf := q.sources ht
    refine ⟨_,a.fast.sub (q.clock.pull hx b.fast),?_⟩
    exact (fast_energy hf.equal a.lapU b.lapU (q.full.positive ht') b.fluct hf.fast).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h₁ (add_nonneg (norm_nonneg _) P.pos.le)) (norm_nonneg _)))
  · intro x hx
    have ht := Ioc_subset_Icc_self hx
    have ht' := q.clock.range ht
    obtain ⟨a⟩ := q.finite.velocity x (hi ht)
    obtain ⟨b⟩ := q.full.velocity _ ht'
    have hf := q.sources ht
    exact ⟨_,a.slow.sub (q.clock.pull hx b.slow),slow_energy he hu hn
      (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) P.pos.le) a.lapV b.lapV hf.slow
      (hf.ratio he q.coeff (q.full.speed _ ht')) b.bound⟩
  intro x hx
  have ht := Ioc_subset_Icc_self hx
  have hb := (q.sources ht).ratio he q.coeff (q.full.speed _ (q.clock.range ht))
  refine ⟨_,(((hasDerivAt_id' x).hasDerivWithinAt.sub (q.clock.deriv _ hx)).const_mul e),?_⟩
  rw [abs_mul,abs_of_pos he]
  let A := ‖matchedU P o x‖+‖matchedV P o x‖+σ
  have ha : 0 ≤ A := add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) P.pos.le
  refine hb.trans ?_
  change 16*η e*(L*A) ≤ energyCost L Y*η e*A
  linarith only [mul_le_mul_of_nonneg_right h₂ (mul_nonneg hη.le ha)]

end FoldExit.Alignment
