module

public import Solution.Dual.Retained

@[expose] public section

/-! # Separation of the retained and omitted inputs to each multiplier -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Dual
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Regularity MeasureTheory
variable {p : Model} {k i j n N : ℕ} {d s t T C L A K M R e : ℝ}
    {w y : X} {u v f g : ℝ → X}
variable {a : ℝ}
open FoldExit.Inner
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

def row (p : Model) (a b w y : X) := specMul p a w + specMul p b y

def omitted (p : Model) (n : ℕ) (φ : Reaction) (e : ℝ) (r r' : Run) (t : ℝ) :=
  row p (coeff p (dx φ) e r r' t) (coeff p (dy φ) e r r' t)
    (high n (r'.u t)) (high n (r'.v t))

def linearPart (p : Model) (n : ℕ) (φ : Reaction) (e γ : ℝ) (r r' : Run) (t : ℝ) :=
  row p (coeff p (dx φ) e r r' t - flat γ) (coeff p (dy φ) e r r' t)
    (errU n r r' t) (errV n r r' t)

lemma row_shift (hL : 0 < p.L) (a b u v x y : X) (γ : ℝ) :
    row p a b (u+x) (v+y) - γ • u =
      row p (a-flat γ) b u v + row p a b x y := by
  refine values_ext hL fun z _ => ?_
  simp only [row,value_subtract hL,value_add hL,value_smul,value_specMul hL,Spectral.value_flat]
  ring

lemma row_decomposition (hL : 0 < p.L) (hφ : regularOn φ R)
    (h : PairAt p k R C A e t (r.u t) (r.v t) (r'.u t) (r'.v t)) (n : ℕ) (γ : ℝ) :
    (react p φ e (r'.u t) (r'.v t) - react p φ e (r.u t) (r.v t)) - γ • errU n r r' t =
    linearPart p n φ e γ r r' t + omitted p n φ e r r' t := by
  rw [react_chord hL hφ h.start h.finish,sub_self,zero_smul,add_zero,
    split_u n r r' t,split_v n r r' t]
  exact row_shift hL _ _ _ _ _ _ _

lemma shifted_fast (hL : 0 < p.L) (hφ : regularOn p.f R)
    (h : PairAt p k R C A e t (r.u t) (r.v t) (r'.u t) (r'.v t))
    (hd : Difference p n e T r r') (ht : t ∈ Icc 0 T) (γ : ℝ) :
    driftU p n e r r' t - γ • errU n r r' t =
    proj n (linearPart p n p.f e γ r r' t + omitted p n p.f e r r' t) := by
  have hp := (hd.fast.2.2 t ht).1
  rw [drift_u_eq,← row_decomposition hL hφ h,
    ← projCLM_eq_proj n (_ - γ • _),map_sub,map_smul,projCLM_eq_proj,projCLM_eq_proj,hp]

lemma projected_slow (hL : 0 < p.L) (hφ : regularOn p.g R)
    (h : PairAt p k R C A e t (r.u t) (r.v t) (r'.u t) (r'.v t)) (n : ℕ) :
    driftV p n e r r' t =
    proj n (Q (linearPart p n p.g e 0 r r' t + omitted p n p.g e r r' t)) := by
  rw [drift_v_eq,← row_decomposition hL hφ h,zero_smul,sub_zero]

end FoldExit.Dual
