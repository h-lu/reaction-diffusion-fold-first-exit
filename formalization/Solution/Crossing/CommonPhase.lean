module

public import Solution.Crossing.RampFamily

@[expose] public section

/-! # Simultaneous physical time in the two pre-pole bands -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Crossing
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
variable {P : Transport.Paths h l e σ}
open FoldExit.Transport FoldExit.AiryPole FoldExit.AiryAsymp
variable {G₀ : SpatialWindow ip} {a U D₁ δ ξ τ : ℝ} {q : ScalarData} {g : Chart}
variable {Q : PassageBox ip B m E}
variable {N₀ R₀ : ℝ}

def joinAt (P : Paths h l e σ) (δ : ℝ) :=
  fastTime P.z' e (pole ip 0 P.z'-δ)

def changePhase (z z' : Contact) (e s : ℝ) := s-(z.T-z'.T)/η e^2

lemma phase_eq (z z' : Contact) (he : 0 < e) (s : ℝ) :
    fastTime z e (changePhase z z' e s) = fastTime z' e s := by
  have hp := eta_positive he
  unfold fastTime slowTime changePhase
  rw [mul_sub,mul_div_cancel₀ _ (by positivity)]
  ring

lemma phase_shift (he : 0 < e) (hu : η e ≤ 1) (hδ : 0 < δ)
    (ht : |z.T-z'.T| ≤ δ/4*η e^2) (ha : |s-t| ≤ δ/4*η e^2) :
    s-changePhase z z' e (t-δ) ∈ Icc (δ/2) (2*δ) := by
  have hp := eta_positive he
  have hw : |(z.T-z'.T)/η e^2| ≤ δ/4 := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos hp)]
    exact (div_le_iff₀ (sq_pos_of_pos hp)).mpr ht
  have hv := ha.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le hu))
  unfold changePhase
  constructor <;> linarith only [(abs_le.mp hw).1,(abs_le.mp hw).2,(abs_le.mp hv).1,
    (abs_le.mp hv).2,hδ]

structure JointStart (P : Paths h l e σ) (δ : ℝ) : Prop where
  finite : Ramp p B P.n e P.run (joinAt P δ) δ
  full : Ramp p B 0 e P.full (joinAt P δ) δ

lemma JointStart.before (q : JointStart P δ) : joinAt P δ ≤ P.stop :=
  le_min q.finite.time.le q.full.time.le

lemma common_start (h : Setup ip B m E b θ I) (Q : PassageBox ip B m E)
    (l : ℕ) (hδ : 0 < δ) :
    ∃ b₀ > (0:ℝ), ∀ {e σ : ℝ} (P : Paths h l e σ), rampFamily ip B m e δ →
      σ ≤ b₀*η e^2 → JointStart P δ := by
  obtain ⟨T,hT,h₁⟩ := sample_times h l
  obtain ⟨A,hA,h₂⟩ := sample_delay h Q.path l standardAiry
  refine ⟨δ/4/(T+A),by positivity,?_⟩
  intro e σ P hr hs
  have hx := (h₁ P.toSample).2.2
  have hy := (h₂ P.toSample).2.2
  rw [Real.norm_eq_abs] at hx hy
  have hd : (T+A)*σ ≤ δ/4*η e^2 := by
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  have hn : 0 ≤ P.scale := nonneg_of_mul_nonneg_right
    ((norm_nonneg _).trans (h₁ P.toSample).2.2) hT
  have hv := phase_shift (z := P.z) (z' := P.z') (s := pole ip P.n P.z)
    (t := pole ip 0 P.z') P.param.1 (eta_unit P) hδ
    (hx.trans ((mul_le_mul (le_add_of_nonneg_right hA.le) P.reduced
      hn (by positivity)).trans hd))
    (hy.trans ((mul_le_mul (le_add_of_nonneg_left hT.le) P.reduced
      hn (by positivity)).trans hd))
  have hf := hr P.n P.x P.member.2 _ hv
  rw [phase_eq _ _ P.param.1] at hf
  exact ⟨hf,hr 0 P.x P.member.2 _ (by constructor <;> linarith only [hδ])⟩

end FoldExit.Crossing
