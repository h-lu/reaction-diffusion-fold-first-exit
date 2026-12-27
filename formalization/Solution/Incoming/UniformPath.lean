module

public import Solution.Incoming.OuterMatching

@[expose] public section

/-! # Uniform path constants chosen before the input fields -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace FoldExit.Incoming
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

variable {p : Model} {ip : IncomingParams p}

def OperatorWindow.restrict (A : OperatorWindow ip) {R : ℝ} (hr : 0 < R) (hR : R ≤ ip.R_inc) :
    OperatorWindow (ip.withRadius hr hR) := by
  refine ⟨A.E,A.V,A.hE,A.hV,?_,A.Fbound,A.Gbound,A.L,A.hF,A.hG,A.hL,
    fun n => (A.fast n).restrict hR,fun n => (A.slow n).restrict hR,?_⟩
  · intro n e T t u₀ v₀ u v Y he ht ht' ht'' hu hw hbd
    exact A.velocity n he ht ht' ht'' hu hw (fun s hs =>
      ⟨(hbd s hs).1.trans_le hR,(hbd s hs).2.trans_le hR⟩)
  intro n a b v w g fv d ha hb hv hw hu hy
  exact A.equilibrium n (ha.trans_le hR) (hb.trans_le hR)
    (hv.trans_le hR) (hw.trans_le hR) (hu.trans_le hR) (hy.trans_le hR)

structure UniformPath (ip : IncomingParams p) (b M : ℝ) : Prop where
  pos : 0 < M
  near : ∀ {D : LagBall ip} {n : ℕ} {c σ : ℝ} {z : Contact} {w : X},
    ReducedWindow ip D n b c σ z w →
    let g := buildChart ip.rp.fc n
    ν p n g z ∈ Icc (3/8:ℝ) 3 ∧
    ∀ θ ∈ Icc (b/4) z.T,
      ‖z.path θ - z.v‖ ≤ M * (z.T-θ) ∧
      ∃ V, proj n V = V ∧ lap p (z.path θ) (V - slow p n g (z.path θ)) ∧
        HasDerivWithinAt z.path V (Iic θ) θ ∧ ‖V‖ ≤ M

theorem uniform_path (ha : admissible p) :
    ∃ ip : IncomingParams p, Nonempty (OperatorWindow ip) ∧
      ∃ b₀ > (0:ℝ), ∀ b ∈ Ioo 0 b₀, ∃ M, UniformPath ip b M := by
  obtain ⟨ip,⟨A⟩⟩ := operator_window ha
  obtain ⟨R,hR,hR',b₀,hb₀,_,hf⟩ := reduced_path_strong_and_height ip ha
  have hRi : R ≤ ip.R_inc := hR'.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let ip' := ip.withRadius hR hRi
  refine ⟨ip',⟨A.restrict hR hRi⟩,b₀,hb₀,?_⟩
  intro b hb
  obtain ⟨M,hM,_,_,_,_,hh⟩ := hf b hb
  refine ⟨M,hM,?_⟩
  intro D n c σ z w h g
  have hwin : ∀ t ∈ Icc 0 z.T, onLower p n g (z.path t) ∧ ‖z.path t‖ < R ∧
      ‖Q (z.path t)‖ < R ∧ |g.low (z.path t)| < R := by
    intro t ht
    have h₁ := (h.path t ht).1.trans_le D.hinc
    exact ⟨h.red.2.2.1 t ht,h₁,(norm_Q_le _).trans_lt h₁,
      ((h.path t ht).2.trans (half_lt_self D.hR)).trans_le D.hinc⟩
  obtain ⟨hα,hd,V,_,hV⟩ := hh n h.red (by linarith only [h.lo,hb.1]) h.hi h.small
    hwin (reduced_proj_velocity h.red)
  refine ⟨?_,?_⟩
  · have hpos := (by norm_num : (0:ℝ)<3/4).trans_le hα.1
    have hl := (le_div_iff₀ hpos).mp hd.1
    have hu := (div_le_iff₀ hpos).mp hd.2
    change ν p n (buildChart ip.rp.fc n) z ∈ Icc (3/8:ℝ) 3
    exact ⟨by linarith only [hl,hα.1],by linarith only [hu,hα.2]⟩
  intro θ hθ
  obtain ⟨hp,hl,hd,hv,hy,_⟩ := hV θ hθ
  exact ⟨hy,V θ,hp,hl,hd,hv⟩

end FoldExit.Incoming
