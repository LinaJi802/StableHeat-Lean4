import checks.AbsorbingCone
import checks.MassExit

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}


open SourceStop


theorem gap_martingale (H : Twin N μ η X Y u u') (ht : t ≤ 1) (hh : 0 < h) (z x) :
    Martingale (fun i : Icc (0:ℝ) t => Laplace.G X Y a z h t x i.val) (Horizon.during ℱ t) P := by
  refine ⟨fun i => (Laplace.read H i.property.1 i.property.2 hh z x).stronglyMeasurable,?_⟩
  intro i j hij
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _)
    (Laplace.int H j.property.1 j.property.2 ht hh z x)
    (fun _ _ _ => (Laplace.int H i.property.1 i.property.2 ht hh z x).integrableOn)
    (fun _ hA _ => (Laplace.martingale H i.property.1 hij j.property.2 ht hh hA z x).symm)
    (Laplace.read H i.property.1 i.property.2 hh z x).aestronglyMeasurable).symm

lemma gap_endpoint (H : Twin N μ η X Y u u') (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h) (z x) :
    Endpoint P ℱ (Laplace.stopG X Y a z h t x) := by
  have hi := Laplace.int H ht.1 le_rfl ht.2 hh z x
  refine ⟨by rwa [Laplace.stopG,min_eq_right ht.2],?_,Laplace.right H ht.1 hh z x⟩
  intro s hs
  rw [Laplace.stopG,Laplace.stopG,min_eq_right ht.2]
  rcases le_total s t with he|he
  · rw [min_eq_left he]
    exact (gap_martingale H ht.2 hh z x).condExp_ae_eq
      (i := ⟨s,hs.1,he⟩) (j := ⟨t,ht.1,le_rfl⟩) he
  rw [min_eq_right he,condExp_of_stronglyMeasurable (ℱ.le s)
    (((Laplace.read H ht.1 le_rfl hh z x).mono (ℱ.mono he) le_rfl).stronglyMeasurable) hi]

lemma gap_optional (H : Twin N μ η X Y u u') (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h)
    {τ : Ω → ℝ} (G : Bounded ℱ τ) (hA : MeasurableSet[G.stop.measurableSpace] A) (z x) :
    (∫ w in A, Laplace.G X Y a z h t x (min (τ w) t) w ∂P) =
      ∫ w in A, Laplace.G X Y a z h t x t w ∂P := by
  have he := (gap_endpoint H ht hh z x).mean_event G hA
  simpa only [Laplace.stopG,min_eq_right ht.2] using he

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.gap_martingale
#print axioms StableHeat.Growth.Sampling.gap_endpoint
#print axioms StableHeat.Growth.Sampling.gap_optional

