import checks.ComponentRemainders
import checks.ShootingTable

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cert
variable {a w x : ℝ} {A W : ℤ} {b : Bool} {n k : ℕ} {Y D Z : Cert.Box}

def TaylorVerified (a w : ℝ) (A W : ℤ) (b : Bool) (test : Cert.Box → Bool) :=
  ∃ P : Curve a w, ShootingEquation a w P.y ∧
    (∀ k < 500, ∃ Y, run A b W k = some Y ∧
      let D := proposed A k Y
      ok A b k Y D = true ∧ TaylorStage P A k Y D 33 ∧
      run A b W (k+1) = some (nextBox A k Y D)) ∧
    (∃ Z, run A b W 500 = some Z ∧ test Z = true ∧ Z.Holds (P.y 10))

theorem trace_taylor (ha : Represents A a) (hw : (W:ℝ) = w * scale)
    (P : Curve a w) (hr : run A b W 500 = some Z) (hk : k < 500) :
    ∃ Y, run A b W k = some Y ∧
      let D := proposed A k Y
      ok A b k Y D = true ∧ TaylorStage P A k Y D 33 ∧
      run A b W (k+1) = some (nextBox A k Y D) := by
  obtain ⟨Y,hy,hs,ht,_,_,hd,_,_⟩ := slab_verified ha hw P hr hk
  have h₀ : 0 ≤ timeAt k := by simpa only [time_zero] using time_mono (Nat.zero_le k)
  have h₁ : timeAt (k+1) ≤ 10 := by
    simpa only [time_final] using time_mono (Nat.succ_le_of_lt hk)
  have hi : Icc (timeAt k) (timeAt (k+1)) ⊆ window := (Icc_subset_Icc h₀ h₁).trans covers
  have hc := ht
  simp only [ok,Bool.and_eq_true] at hc
  refine ⟨Y,hy,ht,taylor_stage P ha hi hs hd hc.1.1 33,?_⟩
  simp [run,hy,ht]

theorem certifies_stages (ha : Represents A a) (hw : (W:ℝ) = w * scale)
    {test : Cert.Box → Bool} (ht : (run A b W 500).any test = true) :
    TaylorVerified a w A W b test := by
  obtain ⟨P⟩ := exists_curve a w
  cases hr : run A b W 500 with
  | none => simp [hr] at ht
  | some Z =>
    obtain ⟨he,hs⟩ := run_sound ha hw P le_rfl hr
    rw [time_final] at he hs
    exact ⟨P,coordinate_equations P.init
      (fun x hx => P.ode _ (covers hx) (hs x hx (by decide)).1.le),
      fun _ hk => trace_taylor ha hw P hr hk,Z,hr,by simpa [hr] using ht,he⟩

theorem all_taylor_stages :
    TaylorVerified lower wLo aMinus wMinus true lowerTest ∧
    TaylorVerified upper wHi aPlus wPlus false upperTest :=
  ⟨certifies_stages rep_lower rep_wMinus certifiedLower,
   certifies_stages rep_upper rep_wPlus certifiedUpper⟩

end Details

end Manuscript

#print axioms Manuscript.Details.trace_taylor
#print axioms Manuscript.Details.certifies_stages
#print axioms Manuscript.Details.all_taylor_stages

