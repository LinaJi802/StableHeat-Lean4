import checks.PairExitExact
import checks.DriftIsContinuous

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

def testedRate (f : ℝ → ℝ) (u : States) := (1/2:ℝ)*localTest (lap f) u

lemma rate_bound (ho : Ordered u) (hf : Mask f L)
    (hi : net u ≤ 2*localTest f u) : testedRate f u ≤ L*localTest f u := by
  have hc : localTest (lap f) u ≤ L*net u :=
    diff_bound ho (lap_test hf) (fun x => (le_abs_self _).trans (hf.curvature x))
  unfold testedRate
  linarith only [hc,mul_le_mul_of_nonneg_left hi hf.pos]

lemma rates_before (hf : Mask f L) (hg : Mask g L)
    (hu : regularPair (walk a d u w)) (hv : regularPair (walk a d v w))
    (ho : Ordered (evolve a d u t w)) (hp : Ordered (evolve a d v t w))
    (ht : 0 ≤ t) (h : ↑t < pairExit a d u v f g w) :
    testedRate f (evolve a d u t w) ≤ L * track a d u f w t ∧
    testedRate g (evolve a d v t w) ≤ L * track a d v g w t := by
  obtain ⟨h₁,h₂⟩ := pair_before hf hg hu hv ht h
  exact ⟨rate_bound ho hf h₁,rate_bound hp hg h₂⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.rate_bound
#print axioms StableHeat.Cut.Concentration.rates_before

