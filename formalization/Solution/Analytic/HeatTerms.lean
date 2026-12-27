module

public import Solution.Analytic.HeatCoefficients

public section

/-! # The three leading terms after cancellation of the slow mean derivative -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Analytic
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

set_option autoImplicit false
open FoldExit.Incoming FoldExit.Regularity FoldExit.Smoothing FoldExit.Tails
open FoldExit.Inner hiding amplitude
open FoldExit.ReducedError FoldExit.SmoothGraph
variable {p : Model} {ip : IncomingParams p} {B : Box} {m : Family} {I : Leakage.Branch}
  {A C M K b R E θ t s T L c r δ σ d D ε a : ℝ} {x : Input} {z z' : Contact}
  {i j n N l k : ℕ} {h : Setup ip B m E b θ I} {u v w y : X}
  {gp : GraphParams p} {fc : FoldChartParams p} {D₀ : LagBall ip}
variable {Y Y' W : ℝ × X} {F₀ : ℝ × X → ℝ} {ρ : ℝ}
open FoldExit.CoeffError

lemma Rates.basePair (H : Rates h N) :
    paired Test.scale (fun i : Test h N => FoldExit.base i.n B m (down p i.x.2))
      (fun i => FoldExit.base 0 B m (down p i.x.2)) := by
  obtain ⟨K,hK,hp⟩ := H.win.jets
  have hb := values (N := Test.n) (H.inputs.shift B.ρ) (by decide : 0 < 4)
    (surface_control ip.rp.fc.fb.hL ip.rp.fc.fb.gp) (fast_bound ip.rp.fc.fb.hL ip.rp.fc.fb.gp)
    hK (fun i => (hp i.n i.x i.member).value)
  apply (H.times.pair (H.fields.pair hb)).congr
  · intro i
    unfold FoldExit.base
    rw [h.H.graph]
    rfl
  intro i
  unfold FoldExit.base
  rw [h.H.graph]
  rfl

lemma Rates.secondPair (H : Rates h N) (A : Airy) :
    paired Test.scale (fun i : Test h N => second p i.n (m.graph i.n) i.z B A)
      (fun i => second p 0 (m.graph 0) i.z' B A) := by
  obtain ⟨hk,hn,_⟩ := H.coefficients
  have hd := (paired.constant hk.bounds.nn A.ζ).div (hk.mul hn).root
  rw [h.H.graph]
  exact hd.smul ((paired.constant hk.bounds.nn (1:ℝ)).pair (H.velocities.pair H.observation))

lemma zero_log {g : Chart} (hp : psi p n g z = 0) (B : Box) :
    logTerm p n g z B =
      -(cubic p n g z / (κ p n g z)^2) • ((1,z.V,sectionD g z B z.V) : Exit) := by
  simp [logTerm,Y,J,hp,Prod.smul_mk]

lemma Rates.logPair (H : Rates h N) :
    paired Test.scale (fun i : Test h N => logTerm p i.n (m.graph i.n) i.z B)
      (fun i => logTerm p 0 (m.graph 0) i.z' B) := by
  obtain ⟨hk,_,hc⟩ := H.coefficients
  have hd := (hc.div hk.square).neg
  rw [h.H.graph]
  apply (hd.smul ((paired.constant hk.bounds.nn (1:ℝ)).pair
    (H.velocities.pair H.observation))).congr
  · exact fun i => (zero_log (psi_zero H.win.zero (input_red h.H i.n i.member)) B).symm
  exact fun i => (zero_log (psi_zero H.win.zero (input_red h.H 0 i.member)) B).symm

lemma exit_error {f g : Test h N → Exit} (hf : paired Test.scale f g) :
    ∃ C > (0:ℝ), ∀ i, size (f i-g i) ≤ C*i.scale := by
  obtain ⟨C,hc,hb⟩ := hf
  refine ⟨3*C,by positivity,fun i => (Estimate.le_norm _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i).2.2 (by norm_num)

theorem Rates.leading_terms (H : Rates h N) (A : Airy) :
    ∃ K > (0:ℝ), ∀ i : Test h N, ∀ f,
      leading (terms p i.n B m A f i.x) (terms p 0 B m A f i.x) ≤ K*i.scale := by
  obtain ⟨C,hc,h₁⟩ := exit_error H.basePair
  obtain ⟨D,hd,h₂⟩ := exit_error (H.secondPair A)
  obtain ⟨K,hk,h₃⟩ := exit_error H.logPair
  refine ⟨C+D+K,by positivity,?_⟩
  intro i f
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add (h₁ i) (h₂ i)) (h₃ i)

end FoldExit.Analytic
