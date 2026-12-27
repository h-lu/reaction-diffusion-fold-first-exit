module

public import Solution.Incoming.ContactForcing

@[expose] public section

/-! # The stable elliptic correction, with its projection and mean constraints -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {n : ℕ}
    {v w : X} {b c σ M θ s t d : ℝ} {z : Contact} {J : LagRates}

def stableValue (fc : FoldChartParams p) (n : ℕ) (z : Contact) :=
  let g := buildChart fc n
  solveStableNeg1 fc.fb.hL fc.fb.gp n (critical g z) z.v
    (invQCLM p (forcingAt p n g z))

def readout (p : Model) (n : ℕ) (g : Chart) (z : Contact) (y : X) :=
  avg (fderiv ℝ (fun b => F p n 0 b z.v) (resting g z) y + F₁ p n (resting g z) z.v)

lemma ReducedWindow.contact_domain (h : ReducedWindow ip D n b c σ z w) :
    let g := buildChart ip.rp.fc n
    let gp := ip.rp.fc.fb.gp
    |critical g z| < gp.A_g ∧ ‖z.v‖ < gp.V_g := by
  let fc := ip.rp.fc
  have hp := (h.field z.T (right_mem_Icc.mpr h.red.1.le)).lower
  have h₁ : |(buildChart fc n).low z.v| < fc.A_c := hp.2.1
  have h₂ : ‖z.v‖ < fc.V_c := hp.1.2.1
  intro g gp
  rw [← h.contact_low]
  exact ⟨(by linarith only [h₁,fc.hA_eq,fc.fb.hA₀_pos] :
    |(buildChart fc n).low z.v| < fc.fb.A₀).trans_le fc.fb.hA₀_le,
    (by linarith only [h₂,fc.hV_eq,fc.fb.hV₀_pos] : ‖z.v‖ < fc.fb.V₀).trans_le fc.fb.hV₀_le⟩

theorem ReducedWindow.stable_equation (h : ReducedWindow ip D n b c σ z w) :
    let g := buildChart ip.rp.fc n
    let a := critical g z
    let y := stableValue ip.rp.fc n z
    proj n y = y ∧ avg y = 0 ∧ lap p y (-drift p n g z a - stable p n g z a y) := by
  intro g a y
  let fc := ip.rp.fc
  let T := transOp p fc.fb.hL fc.fb.gp n a z.v
  let L := fderiv ℝ (fun u => F p n 0 u z.v) (resting g z)
  obtain ⟨hp,ha⟩ := h.contact_forcing
  obtain ⟨h₁,h₂⟩ := h.contact_domain
  obtain ⟨hy,hm,hl⟩ := solveStableNeg1_invQ fc.fb.hL fc.fb.gp n h₁ h₂ hp
  refine ⟨hy,hm,?_⟩
  change lap p y (-T (forcingAt p n g z + L y)) at hl
  have he : T (forcingAt p n g z) = drift p n g z a := ha
  rw [map_add,he,show ∀ x w : X, -(x+w) = -x-w by intros; abel] at hl
  exact hl

theorem ReducedWindow.inner_source (h : ReducedWindow ip D n b c σ z w) :
    let g := buildChart ip.rp.fc n
    innerSource p n g z (readout p n g z (stableValue ip.rp.fc n z)) :=
  ⟨_,h.stable_equation.1,h.stable_equation.2.1,h.stable_equation.2.2,rfl⟩

end FoldExit.Incoming
