import checks.DriftOverIntervals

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

def netIntegral (a d : ℝ) (u : States) (s t : ℝ) (w : World) :=
  ∫ r in Ioc s t, net (evolve a d u r w)

lemma net_integrable (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u)
    (hs : 0 ≤ s) (t) (hA : MeasurableSet[flow a s] A) :
    Integrable (fun q : ℝ × World => net (evolve a d u q.1 q.2))
      ((volume.restrict (Ioc s t)).prod ((base a).restrict A)) := by
  have hm : Measurable (fun q : ℝ × World => net (evolve a d u q.1 q.2)) :=
    (mass_meas.comp (mstate _ _ _ measurable_fst measurable_snd)).sub
      (mass_meas.comp (mstate _ _ _ measurable_fst measurable_snd))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (hu.mean ha hd (hs.trans hr.1.le)).1.int.integrableOn
  refine (integrable_const (∫ w in A, net (evolve a d u s w) ∂base a)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  refine (fair_net ha hd u hs hr.1.le hA).symm.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (hu.evolves ha hd)] with w hw
  exact ((Real.norm_eq_abs _).trans (abs_of_nonneg (hw r).nn)).symm

lemma net_integral_event (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u)
    (hs : 0 ≤ s) (ht : s ≤ t) (hA : MeasurableSet[flow a s] A) :
    (∫ w in A, netIntegral a d u s t w ∂base a) =
      ∫ w in A, (t-s)*net (evolve a d u s w) ∂base a := by
  unfold netIntegral
  rw [← integral_integral_swap (net_integrable ha hd hu hs t hA),integral_const_mul]
  have he : ∀ᵐ r ∂volume.restrict (Ioc s t),
      (∫ w in A, net (evolve a d u r w) ∂base a) =
        ∫ w in A, net (evolve a d u s w) ∂base a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact fair_net ha hd u hs hr.1.le hA
  rw [integral_congr_ae he,setIntegral_const,smul_eq_mul,volume_real_Ioc_of_le ht]

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.net_integrable
#print axioms StableHeat.Cut.Concentration.net_integral_event

