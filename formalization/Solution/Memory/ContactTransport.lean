module

public import Solution.Memory.MeanFreePath

public section

/-! # Uniform transport from the prescribed slow input to the reduced contact -/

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

lemma contact_transport (H : LinearFeedback p) (L : LayerBox ip B m E) (hx : x ∈ ball p B)
    (ha : travel ip.rp.fc.fb.gp.C_v B.b ≤ 1) :
    let z := contact p 0 m x
    let i := Q (down p x.2)
    ‖Q z.v-heat p z.T i‖ ≤ travel ip.rp.fc.fb.gp.C_v B.b*‖i‖ := by
  intro z i
  let g := buildChart ip.rp.fc 0
  let K := ip.rp.fc.fb.gp.C_v
  have e := L.window.entry 0 x hx (E/2) ⟨half_pos L.window.hE,half_lt_self L.window.hE⟩
  have hp : 0 ≤ K := ip.rp.fc.fb.gp.hC_v_pos.le
  have hf : ShortFlow p z.T K i (fun t => Q (slow p 0 g (z.path t))) (fun t => Q (z.path t)) := by
    refine ⟨e.red.red.1,hp,travel_small hp e.red.hi ha,?_,?_⟩
    · intro t ht
      have hm := e.red.red.2.1
      rw [proj_zero] at hm
      exact mean_free (mild_mono hm (Icc_subset_Icc_right ht.2.le))
    intro t ht
    have hr := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
    have hr' := Real.sqrt_le_one.mpr ((sub_le_self _ ht.1).trans e.time)
    exact (slow_fluct H (e.red.field _ (Ico_subset_Icc_self ht))).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp
        ((one_le_inv₀ hr).mpr hr')) (norm_nonneg _))
  exact hf.travel e.red.hi (reduced_limit e.red.red)

end FoldExit.Memory
