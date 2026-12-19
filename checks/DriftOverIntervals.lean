import checks.DriftBeforeExit

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}


open ProbabilityTheory
variable {f g : ℝ → ℝ} {L R h : ℝ} {A : Set World}
  {D E : ℝ → ℝ} {S S' : Finset ℝ}

lemma drift_increment (ha : 0 < a) (hd : 0 ≤ d)
    (hi : Good a d u.1 w) (hj : Good a d u.2 w) (hf : Mask f L)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    testedDrift a d u f t w - testedDrift a d u f s w =
      ∫ r in Ioc s t, testedRate f (evolve a d u r w) := by
  have hc := eval_continuous hf.reg.lap_cont hf.curvature
  have h₁ := along (X := state a d u.1) hc (hi.cadlag ha hd) hs t
  have h₂ := along (X := state a d u.2) hc (hj.cadlag ha hd) hs t
  rw [testedDrift,testedDrift,sub_sub_sub_comm,primitive_diff ha hd hi hf hs ht,
    primitive_diff ha hd hj hf hs ht,drift,drift,← mul_sub,← integral_sub h₁ h₂,
    ← integral_const_mul]
  rfl

theorem tested_increment (ha : 0 < a) (hd : 0 ≤ d)
    (hi : Good a d u.1 w) (hj : Good a d u.2 w) (hf : Mask f L)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    track a d u f w t - track a d u f w s =
      (∫ r in Ioc s t, testedRate f (evolve a d u r w)) +
        (testedNoise a d u f t w - testedNoise a d u f s w) := by
  rw [← drift_increment ha hd hi hj hf hs ht]
  linarith only [track_components a d u f w t,track_components a d u f w s]

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.drift_increment
#print axioms StableHeat.Cut.Concentration.tested_increment

