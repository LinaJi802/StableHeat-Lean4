import checks.TransitEnergy

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

variable [IsProbabilityMeasure P] (hf : Transit T f d)
  (H : Segment N μ X ξ T) (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T)
include hf H ha hT

theorem Transit.speed : Speed P ℱ T (currentExp X f) (expSpeed a X f d) := by
  obtain ⟨F,D,hF,he⟩ := hf.mild
  intro s t hs hst ht A hA
  have hi := Dynkin.mild_on hA (H.shrink ht) (H.shrink ht)
    ha hF Ito.zero_flow hs hst ht
  refine Dynkin.Increment.congr hi ?_ ?_
  · filter_upwards [ae_mono (clock_le P hs ht A) (clock_represents H ha hT),
      clock_time (P.restrict A) s t] with q hq hr
    have hb := Icc_subset_Icc hs ht (Ioc_subset_Icc_self hr)
    simp only [Dynkin.source,SPDE.reverse,expSpeed,← (he q.2 hb).1,← (he q.2 hb).2]
    exact force_one (zero_lt_one.trans ha.1) (hf.data hb) hq _
  · have hv (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) :
        meanObs (P.restrict A) X X (SPDE.reverse T F) (SPDE.reverse T Ito.zero) r r =
          ∫ w in A, currentExp X f r w ∂P := by
      simp only [meanObs,currentExp,transform,Dynkin.obs,SPDE.reverse,Ito.zero,(he r hr).1,
        SPDE.eval,integral_zero,add_zero]
    rw [hv t ⟨hs.trans hst,ht⟩,hv s ⟨hs,hst.trans ht⟩]

theorem Transit.square : Speed P ℱ T (mainSquare (currentExp X f)) (squareSpeed a X f d) := by
  obtain ⟨F,D,hF,he⟩ := hf.mild
  intro s t hs hst ht A hA
  have hi := Dynkin.mild_on hA (H.shrink ht) (H.shrink ht)
    ha hF hF hs hst ht
  refine Dynkin.Increment.congr hi ?_ ?_
  · filter_upwards [ae_mono (clock_le P hs ht A) (clock_represents H ha hT),
      clock_time (P.restrict A) s t] with q hq hr
    have hb := Icc_subset_Icc hs ht (Ioc_subset_Icc_self hr)
    simp only [Dynkin.source,SPDE.reverse,squareSpeed,← (he q.2 hb).1,← (he q.2 hb).2]
    exact force_two (zero_lt_one.trans ha.1) (hf.data hb) hq _
  · have hv (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) :
        meanObs (P.restrict A) X X (SPDE.reverse T F) (SPDE.reverse T F) r r =
          ∫ w in A, mainSquare (currentExp X f) r w ∂P := by
      simp only [meanObs,mainSquare,currentExp,transform,Dynkin.obs,SPDE.reverse,(he r hr).1,neg_add,exp_add,sq]
    rw [hv t ⟨hs.trans hst,ht⟩,hv s ⟨hs,hst.trans ht⟩]

theorem Transit.process :
    Process P N T 1 (currentExp X f) (previousExp X f) (expFee a X f d) (expJump a X f ξ) :=
  Process.of_speed ha hT (hf.trace H ha) (hf.changes H ha hT) (hf.speed H ha hT)
    (hf.square H ha hT) (hf.energy H ha hT)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.speed
#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.square
#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.process

