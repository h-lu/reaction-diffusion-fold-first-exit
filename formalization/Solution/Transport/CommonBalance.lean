module

public import Solution.Transport.CommonGraph

@[expose] public section

/-! # Exact residual dynamics at a fixed full reference surface -/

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

def force (ip : IncomingParams p) (n : ℕ) (e : ℝ) (u v : X) :=
  F p n e u v - F p 0 0 (refU ip u v) v

def forcing (ip : IncomingParams p) (n : ℕ) (e : ℝ) (u v V : X) :=
  alongSurface (chart ip) (avg u) v (force ip n e u v) (e • V)

lemma force_tail (ip : IncomingParams p) (n : ℕ) (e : ℝ) (u v : X) :
    force ip n e u v = inc ip e u v - high n (F p 0 e u v) := by
  unfold force inc high F
  simp only [proj_zero]
  abel

lemma mean_split (ip : IncomingParams p) (n : ℕ) (e : ℝ) (u v : X) :
    avg (F p n e u v) = speed p 0 (chart ip) (avg u) v + avg (inc ip e u v) := by
  change _ = _ + (avg (F p 0 e u v)-avg (F p 0 0 (refU ip u v) v))
  unfold speed refU F
  rw [add_sub_cancel,avg_project,proj_zero]

lemma Shadow.diff (q : Shadow ip e u v Y) :
    DifferentiableAt ℝ (surface (chart ip)) (avg u,v) :=
  q.invariant.2.2.2.2.1.differentiableAt (by norm_num)

lemma Shadow.mean (q : Shadow ip e u v Y) : avg (residual ip u v) = 0 :=
  sub_eq_zero.mpr q.invariant.1.symm

def remPath (ip : IncomingParams p) (r : Run) (s : ℝ) := residual ip (r.u s) (r.v s)

lemma Shadow.equation (q : Shadow ip e (r.u t) (r.v t) Y)
    (hu : HasDerivWithinAt r.u W (Iic t) t)
    (hl : lap p (r.u t) (W-F p n e (r.u t) (r.v t)))
    (hv : HasDerivWithinAt r.v (e • V) (Iic t) t) :
    ∃ d, HasDerivWithinAt (remPath ip r) d (Iic t) t ∧
      lap p (remPath ip r t) (d - forcing ip n e (r.u t) (r.v t) V) := by
  have hd := surface_path q.invariant (mean_fast hu hl) hv
  refine ⟨_,hu.sub hd,?_⟩
  unfold forcing
  rw [alongSurface_eq q.diff, map_smul]
  unfold transverse force
  rw [show ∀ f h : X, avg (f-h) = avg f - avg h from fun _ _ => rfl,sub_smul]
  convert lap_subtract hl q.invariant.2.2.2.2.2 using 1
  · rfl
  unfold refU
  abel

end FoldExit.Transport
