module

public import Solution.Observation.FinalRise

@[expose] public section

/-! # A lower bound at the earlier of the two first hits -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FoldExit.Observation
open FoldExit.Spectral FoldExit.PDE FoldExit.Geometry

open FoldExit.Incoming FoldExit.Inner FoldExit.AiryPole FoldExit.AiryAsymp
variable {p : Model} {ip : IncomingParams p} {D : LagBall ip} {B : Box} {S : StripData ip D B.b}
    {J : LagRates} {q₀ e t θ M C d K : ℝ} {n : ℕ} {x : Input} {z : Contact} {r : Run} {v w : X}
    {a b s Y : ℝ} {V : X} {A : OperatorWindow ip} {H : SpatialWindow ip}
    {R σ L U N : ℝ} {g : Chart} {m : Family} {E : ℝ}

def riseWindow (p : Model) (B : Box) (m : Family) (e : ℝ) :=
  ∀ n, ∀ x ∈ ball p B, separates B.ρ (m.run n e x)

theorem physical_rise (P : PassageBox ip B m E) (hh : 1 ≤ p.h) (H : SpatialWindow ip)
    (A : OperatorWindow ip) : ∀ᶠ e in 𝓝[>] (0:ℝ), riseWindow p B m e := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hf⟩ := P.flights hh H A
  filter_upwards [hf,small_power 1 (by decide : 0 < 15) (half_pos P.layer.window.hρ)]
    with e he ha n x hx
  obtain ⟨y,Q,w,h,_⟩ := P.layer.correction n hx
  rw [one_mul] at ha
  exact separates_of_flight (he n x hx y Q w h) ha.le

lemma earlier_mean {r' : Run} (h : separates B.ρ r) (h' : separates B.ρ r')
    (hp : 0 < r.t) (hp' : 0 < r'.t)
    (hu : avg (r.u r.t) = B.ρ) (hu' : avg (r'.u r'.t) = B.ρ) :
    let t := min r.t r'.t
    rise B.ρ*min 1 |r.t-r'.t| ≤ |avg (r.u t)-avg (r'.u t)| := by
  intro t
  unfold t
  rcases le_total r.t r'.t with ht|ht
  · rw [min_eq_left ht,hu,abs_sub_comm r.t,abs_of_nonneg (sub_nonneg.mpr ht)]
    exact (h' _ ⟨hp.le,ht⟩).trans (le_abs_self _)
  rw [min_eq_right ht,hu',abs_sub_comm (avg _),abs_of_nonneg (sub_nonneg.mpr ht)]
  exact (h _ ⟨hp'.le,ht⟩).trans (le_abs_self _)

lemma sync_mean (hu : realizes p B m E) (he : e ∈ Ioo 0 E) (hx : x ∈ ball p B)
    (n j : ℕ) (ht : t ∈ Icc 0 (min (m.run n e x).t (m.run 0 e x).t)) :
    |avg ((m.run n e x).u t)-avg ((m.run 0 e x).u t)| ≤ sync p n m j e x := by
  let r := m.run n e x
  let r' := m.run 0 e x
  have h : avg (r.u t-r'.u t) = avg (r.u t)-avg (r'.u t) := map_sub avgCLM _ _
  refine le_trans ?_ (sync_bound hu hx he ht j)
  rw [← h]
  exact (spatial_mean p j _).trans (le_add_of_nonneg_right (spatial_nonneg p j _))

theorem sync_earlier (hu : realizes p B m E) (he : e ∈ Ioo 0 E) (hx : x ∈ ball p B)
    (h : riseWindow p B m e) (n j : ℕ) :
    rise B.ρ * min 1 (discrepancy p n m .time e x/e) ≤ sync p n m j e x := by
  have hr := realized hu hx he n
  have hr' := realized hu hx he 0
  have hm := earlier_mean (B:=B) (h n x hx) (h 0 x hx) hr.1 hr'.1 hr.2.1 hr'.2.1
  have ht : discrepancy p n m .time e x/e = |(m.run n e x).t-(m.run 0 e x).t| := by
    change |e*(m.run n e x).t-e*(m.run 0 e x).t|/e = _
    rw [← mul_sub,abs_mul,abs_of_pos he.1,mul_div_cancel_left₀ _ he.1.ne']
  rw [ht]
  exact hm.trans (sync_mean hu he hx n j (right_mem_Icc.mpr (le_min hr.1.le hr'.1.le)))

end FoldExit.Observation
