module

public import Solution.Incoming.EnergyDamping
public import Solution.Incoming.PhysicalVelocity
public import Solution.Incoming.MatchedVariation

@[expose] public section

/-! # The exact outer error equation before differentiating the correction

The projected reference velocity is obtained by removing the difference
of the two slow sources. The term with the time variation of R₁ will be
handled by the left modulus in the dissipative comparison.
-/

noncomputable section
open Set
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p} {B : Box} {n : ℕ}
    {v u Y V : X} {e r : ℝ}

def outerError (ip : IncomingParams p) (n : ℕ) (e : ℝ) (u v : X) :=
  u - (buildChart ip.rp.fc n).lower v - e • incomingR ip.rp.fc n v

def departure (ip : IncomingParams p) (n : ℕ) (e : ℝ) (u v : X) :=
  G p n e u v - slow p n (buildChart ip.rp.fc n) v

def fastResidual (ip : IncomingParams p) (n : ℕ) (e : ℝ) (u v : X) :=
  let U := (buildChart ip.rp.fc n).lower v
  F p n e u v - F p n 0 U v - (fderiv ℝ (fun y => F p n 0 y v) U (u-U) + e • F₁ p n U v)

lemma RootField.lower_diff (h : RootField ip n v)
    (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (hh : 0 < (buildChart ip.rp.fc n).height v) :
    DifferentiableAt ℝ (buildChart ip.rp.fc n).lower v := by
  let g := buildChart ip.rp.fc n
  have hi := (hc.2.2.2.2.2.2 v h.lower.1 _ h.lower.2.1).1
  exact (hi.2.2.2.2.1.differentiableAt (by norm_num)).comp
    (f := fun x : X => (g.low x,x)) v
    (((h.lower.2.2.2.2.2.2 hh).2.1.differentiableAt (by norm_num)).prodMk differentiableAt_id)

lemma departure_project (ip : IncomingParams p) (n : ℕ) (e : ℝ) (u v : X) :
    proj n (departure ip n e u v) = departure ip n e u v := by
  rw [departure,← projCLM_eq_proj,map_sub,projCLM_eq_proj,projCLM_eq_proj,slow,proj_G,proj_G]

lemma lap_difference {x y z a b c : X} (hx : lap p x a) (hy : lap p y b)
    (hz : lap p z c) (e : ℝ) : lap p (x-y-e • z) (a-b-e • c) := by
  intro j
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hx j,hy j,hz j]
  ring

lemma RootField.balance (h : RootField ip n v)
    (hc : chartOK p n (buildChart ip.rp.fc n) B)
    (hh : 0 < (buildChart ip.rp.fc n).height v)
    (hp : proj n u = u)
    (hu : lap p u (Y - F p n e u v)) (hv : lap p v (V - G p n e u v)) :
    let g := buildChart ip.rp.fc n
    let U := g.lower v
    let D := fderiv ℝ g.lower v
    let Fu := fderiv ℝ (fun y => F p n 0 y v) U
    let w := outerError ip n e u v
    proj n w = w ∧ ∃ d, lap p w d ∧
      Y - e • D V = d + Fu w + (fastResidual ip n e u v - e • D (departure ip n e u v)) := by
  intro g U D Fu w
  have hl : lap p v ((V-departure ip n e u v) - slow p n g v) := by
    rw [show V-departure ip n e u v-slow p n g v = V-G p n e u v by unfold departure; abel]
    exact hv
  have hs := ip.hsafe_ball 0 ⟨le_rfl,ip.he_safe_pos.le⟩ _ _ h.graph h.small
  obtain ⟨_,hpR,hlR,_⟩ := incomingK_spec ip.rp.fc n h.lower hh hs hl
  obtain ⟨hpU,hlU⟩ := lower_equilibrium hc h.lower
  refine ⟨?_,_,lap_difference hu hlU hlR e,?_⟩
  · unfold w outerError
    rw [← projCLM_eq_proj,map_sub,map_sub,map_smul,projCLM_eq_proj,projCLM_eq_proj,
      projCLM_eq_proj,hp,hpU,hpR]
  change Y - e • D V =
    Y - F p n e u v - -F p n 0 U v -
      e • (D (V-departure ip n e u v) - F₁ p n U v - Fu (incomingR ip.rp.fc n v)) +
      Fu (u-U-e • incomingR ip.rp.fc n v) +
      (F p n e u v - F p n 0 U v - (Fu (u-U) + e • F₁ p n U v) - e • D (departure ip n e u v))
  rw [map_sub,map_sub Fu _ (e • _),map_smul]
  module

end FoldExit.Incoming
