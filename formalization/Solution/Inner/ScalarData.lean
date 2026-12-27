module

public import Solution.Inner.AiryTail
public import Solution.Inner.ScaledDerivative

@[expose] public section

/-! # Scalar coefficients evaluated in the original chart and unshifted variable -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Inner
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.AiryPole FoldExit.AiryAsymp
variable {e a s t K C L : ℝ} {u δ g : ℝ → ℝ}

structure ScalarData where
  k : ℝ
  ν : ℝ
  c : ℝ
  m : ℝ
  d : ℝ
  b : ℝ
  χ : ℝ

namespace ScalarData

variable (q : ScalarData)

abbrev bounded (K : ℝ) := Band q.k q.ν q.c q.m q.d q.b q.χ K

def pole := delayOf q.k q.ν
def W := wFun q.k q.ν
def Y := yFun q.k q.ν
def Z := zFun q.k q.ν q.c q.m q.d q.b q.χ
def logTerm (e : ℝ) := airyLog q.k q.ν e
def shift := timeLog q.k q.ν q.d
def first (e : ℝ) := correction q.k q.ν q.c q.m q.d q.b q.χ e
def rhs (e : ℝ) := residual q.k q.ν q.c q.m q.d q.b q.χ e

def ofContact {p : Model} (fc : FoldChartParams p) (n : ℕ) (z : Contact) (w : X) : ScalarData :=
  let g := buildChart fc n
  let A := Av p n g z
  ⟨κ p n g z,FoldExit.ν p n g z,cubic p n g z,mixed fc n z z.V,A (psi p n g z),A w,
    readout p n g z (stableValue fc n z)⟩

def defect (e : ℝ) (u : ℝ → ℝ) (s : ℝ) := (u s-q.W s)/η e - q.first e s

def discrepancy (e : ℝ) (u : ℝ → ℝ) (s : ℝ) :=
  (deriv u s - q.k*(u s)^2 - q.ν*s)/η e - q.rhs e s

end ScalarData

end FoldExit.Inner
