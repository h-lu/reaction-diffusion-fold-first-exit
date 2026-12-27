module

public import Solution.Memory.SurfaceLimit

@[expose] public section

/-! # Uniform nonvanishing of the memory readout at small levels -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Memory
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp MeasureTheory
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {n : ℕ} {g : Chart}
    {z : Contact} {x x' : Input} {u u' : Exit} {v w w' : X} {E : ℝ} {F₀ : PassageBox ip B m E}
variable {a b s t r T d c K L M δ ε : ℝ} {y y' W W' : ℝ → X} {ξ ξ' h i : X}
    {D : LagBall ip} {S : StripData ip D B.b} {J : LagRates} {q₀ : ℝ} {A : OperatorWindow ip}
variable {fc : FoldChartParams p} {U : ℝ} {j : ℕ}
variable {H : LinearFeedback p} {ι : Type} {l : Filter ι}

def signal (I : Pulse H A) : ℝ :=
  let g := buildChart ip.rp.fc 0
  pairing H g (critical g I.z,I.z.v) (I.s⁻¹ • fluctuation g I.z) (I.a⁻¹ • I.h)

lemma signal_limit :
    let g := buildChart ip.rp.fc 0
    Tendsto (signal (H:=H) (A:=A)) (atFold H A)
      (𝓝 (pairing H g 0 (liftV g 0 0 first) ((μ p 1)⁻¹ • first))) := by
  intro g
  have hy := lift_limit ip.rp.fc (Pulse.critical_limit (H:=H) (A:=A)) Pulse.contact_limit
    Pulse.memory_limit
  have hu := (mulXCLM p H.length).continuous.continuousAt.tendsto.comp
    (Pulse.surface_limit (H:=H) (A:=A))
  exact avgCLM.continuous.continuousAt.tendsto.comp (apply_limit hu hy)

lemma signal_eq (I : Pulse H A) :
    let g := buildChart ip.rp.fc 0
    Av p 0 g I.z I.h = 2*(I.a*(I.s*signal I)) := by
  intro g
  rw [Av,speed_rate H ip.rp.fc I.localV _ I.free]
  simp only [signal,pairing,fluctuation,g,lift_smul,map_smul,smul_apply,smul_eq_mul]
  rw [mul_left_comm I.s I.a⁻¹,mul_inv_cancel_left₀ I.slow.ne',mul_inv_cancel_left₀ I.fast.ne']

theorem pulse_positive (H : LinearFeedback p) (A : OperatorWindow ip) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ I : Pulse H A, I.b = b →
      0 < Av p 0 (buildChart ip.rp.fc 0) I.z I.h := by
  apply eventually_comap.mp
  have he : ∀ᶠ I in atFold H A, 0 < signal I :=
    (signal_limit (H:=H) (A:=A)).eventually (lt_mem_nhds (first_pairing H ip.rp.fc))
  filter_upwards [he] with I h
  rw [signal_eq I]
  exact mul_pos (by norm_num) (mul_pos I.fast (mul_pos I.slow h))

end FoldExit.Memory
