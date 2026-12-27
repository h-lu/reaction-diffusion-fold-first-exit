module

public import Solution.ReducedError.ReducedRestart

@[expose] public section

/-! # Elliptic identities at a root of the graph speed -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.ReducedError
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner hiding amplitude
variable {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
  {J : LagRates} {q₀ E : ℝ} {x : Input} {r : Run} {z : Contact} {m : Family}
open FoldExit.Smoothing
variable {l : ℕ} {b β θ : ℝ}
variable {φ : Reaction} {w' y' : X} {e' : ℝ}
variable {U : Set Input} {δ : ℝ}
open FoldExit.Tails
variable {γ α c d₀ : ℝ} {r' : Run}
open FoldExit.LocalFlow
variable {v₀ u₀ z₀ w₀ : X}
open FoldExit.Dual
variable {F G H U₁ V₁ F₁ G₁ : ℝ → ℝ} {σ τ η₀ : ℝ}
open FoldExit.Convolution
variable {P : ℝ × ℝ → Prop} {B₁ B₂ A₁ A₂ : ℝ}
variable {i₁ i₂ : Kind}
variable {I : Branch}
open FoldExit.Leakage
open FoldExit.Recovery
variable {z' : Contact} {g₀ : Chart}
variable {gp : GraphParams p} {fc : FoldChartParams p} {n' : ℕ} {a' : ℝ}

structure Equilibrium (ip : IncomingParams p) (n : ℕ) (a : ℝ) (w y : X) : Prop where
  coord : |a| < ip.rp.fc.A_c
  inside : FoldExit.inside n (buildChart ip.rp.fc n) y
  fast : ‖w‖ < ip.R_inc
  slow : ‖y‖ < ip.R_inc
  mean : avg w = a
  zero : avg (FoldExit.F p n 0 w y) = 0
  elliptic : lap p w (-FoldExit.F p n 0 w y)

lemma graph_equilibrium (D : LagBall ip) (hy : inside n (buildChart ip.rp.fc n) y)
    (ha : |a| < D.R) (hv : ‖y‖ < D.R) (hz : speed p n (buildChart ip.rp.fc n) a y = 0) :
    Equilibrium ip n a ((buildChart ip.rp.fc n).U a y) y := by
  have hc := chartOK_buildChart ip.rp.fc n (B:=⟨0,0,0,0⟩)
    (by simp [ip.rp.fc.hA_pos]) ip.rp.fc.hV_pos
  have ha' := ha.trans_le (D.hinc.trans (ip.hR_inc_le_A.trans ip.rp.hA_red_le_Ac))
  have hh := (hc.2.2.2.2.2.2 _ hy a ha').1
  refine ⟨ha',hy,D.graph n ha hv,hv.trans_le D.hinc,hh.1,hz,?_⟩
  have h := hh.2.2.2.2.2
  change avg (FoldExit.F p n 0 _ _) = 0 at hz
  rwa [hz,zero_smul,zero_sub] at h

lemma red_equilibrium (h : ReducedWindow ip D n B.b c δ z w) (ht : t ∈ Icc 0 z.T) :
    Equilibrium ip n ((buildChart ip.rp.fc n).low (z.path t)) (redFast ip n z t) (z.path t) := by
  have hl := h.red.2.2.1 t ht
  exact graph_equilibrium D hl.1 ((h.path t ht).2.trans (half_lt_self D.hR))
    (h.path t ht).1 hl.2.2.1

lemma inc_g (ip : IncomingParams p) : ip.R_inc ≤ ip.rp.fc.fb.gp.R_g :=
  ip.hR_inc_le_V.trans (ip.rp.hV_red_le_V0.trans
    (ip.rp.fc.fb.hV₀_le.trans ip.rp.fc.fb.gp.hV_le_R))

lemma Equilibrium.fixed (h : Equilibrium ip n a w y) :
    w = flat a + invLapQ p ip.rp.fc.fb.hL (FoldExit.F p n 0 w y) := by
  ext j
  rw [lp.coeFn_add,Pi.add_apply,flat_apply,invLapQ_apply]
  by_cases hj : j = 0
  · simpa only [hj,ite_true,zero_mul,add_zero] using (show w 0 = a from h.mean)
  · rw [ite_eq_right hj,ite_eq_right hj,zero_add]
    have hy := h.elliptic j
    simp only [lp.coeFn_neg,Pi.neg_apply,neg_mul,neg_inj] at hy
    rw [hy,inv_mul_cancel_left₀ (mu_pos ip.rp.fc.fb.hL (Nat.pos_of_ne_zero hj)).ne']

lemma Equilibrium.lift (h : Equilibrium ip n a w y) (hw : Sob p j w C)
    (hf : Sob p j (FoldExit.F p n 0 w y) K) : Sob p (j+2) w (C+K) := by
  refine ⟨add_nonneg hw.nn hf.nn,fun N => ?_⟩
  refine le_trans (le_of_eq ?_) ((sob_add hw hf).finite N)
  unfold weights
  apply Finset.sum_congr rfl
  intro i hi
  have hy := h.elliptic i
  simp only [lp.coeFn_neg,Pi.neg_apply,neg_mul,neg_inj] at hy
  rw [lp.coeFn_add,Pi.add_apply,hy,pow_add,q]
  ring

end FoldExit.ReducedError
