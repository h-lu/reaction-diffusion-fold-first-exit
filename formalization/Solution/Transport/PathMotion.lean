module

public import Solution.Transport.PairShadows

@[expose] public section

/-! # Velocity witnesses for energy estimates with a common initial time -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Transport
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
variable {P : Paths h l e σ}

structure Motion (p : Model) (n : ℕ) (e : ℝ) (r : Run) (t Y : ℝ) where
  U : X
  V : X
  fast : HasDerivWithinAt r.u U (Iic t) t
  lapU : lap p (r.u t) (U-F p n e (r.u t) (r.v t))
  slow : HasDerivWithinAt r.v (e • V) (Iic t) t
  lapV : lap p (r.v t) (V-G p n e (r.u t) (r.v t))
  bound : ‖V‖ ≤ Y

lemma entry_motion (q : Entry S J q₀ n e x z r) (H : OperatorWindow ip) (he : e < H.E)
    (ht : t ∈ Ioc 0 r.t) (ht' : 2 ≤ t) (hθ : 0 < θ) (hs : θ ≤ e*t)
    (hy : H.V*(1+θ⁻¹) ≤ Y) : Nonempty (Motion p n e r t Y) := by
  obtain ⟨U,hu,hl⟩ := q.fast_velocity ht
  obtain ⟨V,hv,_,hl',hb⟩ := q.slow_velocity H he ht ht'
  exact ⟨⟨U,V,hu,hl,hv,hl',hb.trans ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (inv_anti₀ hθ hs)) H.hV.le).trans hy)⟩⟩

lemma PairBounds.motion (q : PairBounds h l H Y) (g : Ready P H)
    (ht : t ∈ Icc (θ/e) P.stop) :
    Nonempty (Motion p P.n e P.run t Y) ∧ Nonempty (Motion p 0 e P.full t Y) :=
  ⟨entry_motion P.first H g.velocity (P.times ht).1 (g.two ht) h.width.pos (P.since ht).2 q.velocity,
    entry_motion P.second H g.velocity (P.times ht).2 (g.two ht) h.width.pos (P.since ht).2 q.velocity⟩

def history (P : Paths h l e σ) (t A : ℝ) :=
  ∀ y ∈ Icc (θ/e) t, atDistance p 0 P.run P.full y A

lemma history.now (hh : history P t A) (ht : θ/e ≤ t) :
    ‖P.run.u t-P.full.u t‖ ≤ A ∧ ‖P.run.v t-P.full.v t‖ ≤ A := by
  have hb := hh t (right_mem_Icc.mpr ht)
  rw [norm_sub_rev,norm_sub_rev (P.run.v t)]
  exact ⟨hb.fast.norm,hb.slow.norm⟩

lemma history.shrink (hh : history P t A) (hs : s ≤ t) : history P s A :=
  fun y hy => hh y ⟨hy.1,hy.2.trans hs⟩

end FoldExit.Transport
