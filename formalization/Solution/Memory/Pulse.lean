module

public import Solution.Memory.NormalizedFlow

@[expose] public section

/-! # Pairs of perturbations with arbitrary positive amplitudes -/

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

/-- Data needed from a contact and a transported memory difference. -/
structure Pulse (H : LinearFeedback p) (A : OperatorWindow ip) where
  b : ℝ
  a : ℝ
  s : ℝ
  z : Contact
  i : X
  h : X
  fast : 0 < a
  slow : 0 < s
  size : s ≤ b
  root : center p b ∈ Ioo (-(2 * Real.sqrt b)) (-(Real.sqrt b / 2))
  time : z.T ∈ Ioc 0 (2*b)
  mean : avg z.v = b-z.T
  localV : ‖z.v‖ < ip.rp.fc.fb.gp.R_g
  localQ : ‖Q z.v‖ < ip.rp.fc.Z_c
  free : avg h = 0
  initial : ‖i-a • ((decay p b)⁻¹ • first)‖ ≤ a*(4*forceFactor H*b)
  finite : ‖h-heat p z.T i‖ ≤ travel (2*A.linear) b*‖i‖
  field : ‖Q z.v-heat p z.T (s • first)‖ ≤ travel ip.rp.fc.fb.gp.C_v b*‖s • first‖

def atFold (H : LinearFeedback p) (A : OperatorWindow ip) :=
  comap (@Pulse.b _ _ H A) (𝓝[>] (0:ℝ))

lemma level_limit : Tendsto Pulse.b (atFold H A) (𝓝[>] 0) := tendsto_comap

lemma Pulse.small : Tendsto (@Pulse.b _ _ H A) (atFold H A) (𝓝 0) :=
  level_limit.mono_right nhdsWithin_le_nhds

lemma Pulse.amplitude : Tendsto Pulse.s (atFold H A) (𝓝 0) :=
  squeeze_zero (fun I => I.slow.le) (fun I => I.size) Pulse.small

lemma Pulse.duration : Tendsto (fun I => I.z.T) (atFold H A) (𝓝 0) :=
  squeeze_zero (fun I => I.time.1.le) (fun I => I.time.2)
    (by simpa using (Pulse.small (H:=H) (A:=A)).const_mul 2)

lemma Pulse.center_limit : Tendsto (fun I => center p I.b) (atFold H A) (𝓝 0) := by
  have hs := (Pulse.small (H:=H) (A:=A)).sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ (fun I => I.root.1.le) (fun I => I.root.2.le)
  · simpa using (hs.const_mul 2).neg
  simpa using (hs.div_const 2).neg

lemma Pulse.initial_limit :
    Tendsto (fun I => I.a⁻¹ • I.i) (atFold H A) (𝓝 ((μ p 1)⁻¹ • first)) := by
  have hd : Tendsto (fun I => decay p I.b) (atFold H A) (𝓝 (μ p 1)) := by
    simpa only [decay,mul_zero,sub_zero] using
      ((Pulse.center_limit (H:=H) (A:=A)).const_mul 2).const_sub (μ p 1)
  have he := (Pulse.small (H:=H) (A:=A)).const_mul (4*forceFactor H)
  rw [mul_zero] at he
  exact close_limit ((hd.inv₀ (mu_pos H.length one_pos).ne').smul_const first) he
    (fun I => normalize_error I.fast I.initial)

lemma Pulse.memory_limit :
    Tendsto (fun I => I.a⁻¹ • I.h) (atFold H A) (𝓝 ((μ p 1)⁻¹ • first)) :=
  transport_limit p Pulse.duration (fun I => I.time.1.le) Pulse.fast Pulse.initial_limit
    ((travel_limit (2*A.linear)).comp level_limit) Pulse.finite

lemma Pulse.field_limit :
    Tendsto (fun I => I.s⁻¹ • Q I.z.v) (atFold H A) (𝓝 first) := by
  have h : Tendsto (fun I => I.s⁻¹ • I.s • first) (atFold H A) (𝓝 first) :=
    tendsto_const_nhds.congr (fun I => (inv_smul_smul₀ I.slow.ne' first).symm)
  exact transport_limit p (l:=atFold H A) (a:=Pulse.s) (f:=fun I => I.s • first)
    (k:=fun I => Q I.z.v) (T:=fun I => I.z.T) (e:=fun I => travel ip.rp.fc.fb.gp.C_v I.b)
    Pulse.duration (fun I => I.time.1.le) Pulse.slow h
    ((travel_limit ip.rp.fc.fb.gp.C_v).comp level_limit) Pulse.field

end FoldExit.Memory
