import checks.FourBoxTests
import checks.CertifiedTaylorStages

noncomputable section
namespace StableHeat.Cert
open Real Set Filter Topology
variable {a w : ℝ} {A W : ℤ} {b : Bool} {k n : ℕ} {Y D Z : Box}

open Manuscript.Details

def VerifiedTrace (a w : ℝ) (A W : ℤ) (b : Bool) (test : Box → Bool) : Prop :=
  ∃ P : Curve a w, ShootingEquation a w P.y ∧
    (∀ k < 500, ∃ Y, run A b W k = some Y ∧ Y.Holds (P.y (timeAt k)) ∧
      let trial := candidate A k Y (Y.map I.enlarge)
      ∃ j < 4, trial j = proposed A k Y ∧
        (imageBox A k Y (trial j)).fits (trial j) = true ∧
        (∀ i < j, (imageBox A k Y (trial i)).fits (trial i) = false) ∧
        (b = true → 99988 * 10^71 < (trial j).g.lo) ∧
        (b = true → ∀ v, (trial j).Holds v → 0.99988 < v 2) ∧
        (stepImage a k Y (trial j) ⊆ interior {v | (trial j).Holds v}) ∧
        (∀ t ∈ Icc (timeAt k) (timeAt (k+1)), (trial j).Holds (P.y t)) ∧
        TaylorStage P A k Y (trial j) 33 ∧
        run A b W (k+1) = some (nextBox A k Y (trial j)) ∧
        (nextBox A k Y (trial j)).Holds (P.y (timeAt (k+1)))) ∧
    (∃ Z, run A b W 500 = some Z ∧ test Z = true ∧ Z.Holds (P.y 10))

theorem checked_trace (ha : Represents A a) (hw : (W:ℝ) = w * scale)
    {test : Box → Bool} (ht : TaylorVerified a w A W b test) :
    VerifiedTrace a w A W b test := by
  obtain ⟨P,hP,h,Z,hZ,hf,hx⟩ := ht
  refine ⟨P,hP,fun k hk => ?_,Z,hZ,hf,hx⟩
  obtain ⟨Y,hy,h₀,h₁,h₂⟩ := h k hk
  obtain ⟨D,hd,hs,_,hi,_,he,hn,hg⟩ := slab_verified ha hw P hZ hk
  rw [hy] at hd
  obtain rfl := Option.some.inj hd
  obtain ⟨j,hj,ht',hfit,hprev,hg'⟩ := four_tests h₀
  refine ⟨_,hy,hs,j,hj,ht',hfit,hprev,hg',?_⟩
  rw [ht']
  exact ⟨fun hb v hv => by convert hg hb v hv using 1; norm_num,hi,he,h₁,h₂,hn⟩

theorem both_complete_traces :
    VerifiedTrace lower wLo aMinus wMinus true lowerTest ∧
    VerifiedTrace upper wHi aPlus wPlus false upperTest :=
  ⟨checked_trace rep_lower rep_wMinus all_taylor_stages.1,
   checked_trace rep_upper rep_wPlus all_taylor_stages.2⟩

end StableHeat.Cert

#print axioms StableHeat.Cert.checked_trace
#print axioms StableHeat.Cert.both_complete_traces
