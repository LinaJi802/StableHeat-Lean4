import checks.OneMaskInnovation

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

lemma primitive_diff (ha : 0 < a) (hd : 0 ≤ d) (hw : Good a d μ w) (hf : Mask f L)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    primitive a d μ f t w - primitive a d μ f s w = drift (state a d μ) f w s t := by
  have hc := eval_continuous hf.reg.lap_cont hf.curvature
  have hi := along (X := state a d μ) hc (hw.cadlag ha hd) le_rfl s
  have hj := along (X := state a d μ) hc (hw.cadlag ha hd) hs t
  unfold primitive drift
  rw [← Ioc_union_Ioc_eq_Ioc hs ht,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc hi hj,mul_add,add_sub_cancel_left]

lemma innovation_increment (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (ht : s ≤ t) (hf : Mask f L) :
    innovationAt a d μ f t - innovationAt a d μ f s =ᵐ[base a]
      centered a (Joint.single a d μ s t f) := by
  filter_upwards [good ha hd μ,Cut.weak ha hd μ hs ht hf.reg] with w hw he
  have h := primitive_diff (zero_lt_one.trans ha.1) hd.le hw hf hs ht
  unfold primitive at h
  refine Eq.trans ?_ he
  rw [Pi.sub_apply,innovationAt,innovationAt,Joint.output,Joint.output,← h]
  ring

lemma innovation_event (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (ht : s ≤ t) (hf : Mask f L) (hA : MeasurableSet[flow a s] A) :
    (∫ w in A, innovationAt a d μ f s w ∂base a) =
      ∫ w in A, innovationAt a d μ f t w ∂base a := by
  symm
  rw [← sub_eq_zero,← integral_sub (innovation_int ha hd μ (hs.trans ht) hf).integrableOn
    (innovation_int ha hd μ hs hf).integrableOn]
  refine (integral_congr_ae (ae_restrict_of_ae (innovation_increment ha hd μ hs ht hf))).trans ?_
  exact (Joint.single_aware ha hd μ hs ht hf.reg.bb).conditional
    (fun _ _ hp => ite_eq_right fun h => h.1.not_ge hp) hA

theorem innovation_martingale (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hf : Mask f L) :
    Martingale (fun t : ℝ≥0 => innovationAt a d μ f t) (HalfLine.shorten (flow a)) (base a) := by
  constructor
  · exact fun i => (innovation_read _ _ _ i.coe_nonneg hf).stronglyMeasurable
  intro i j hij
  change (base a)[innovationAt a d μ f j | flow a (i:ℝ)] =ᵐ[base a] innovationAt a d μ f i
  exact (ae_eq_condExp_of_forall_setIntegral_eq ((flow a).le (i:ℝ))
    (innovation_int ha hd μ j.coe_nonneg hf)
    (fun _ _ _ => (innovation_int ha hd μ i.coe_nonneg hf).integrableOn)
    (fun _ hA _ => innovation_event ha hd μ i.coe_nonneg hij hf hA)
    (innovation_read _ _ _ i.coe_nonneg hf).aestronglyMeasurable).symm

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.primitive_diff
#print axioms StableHeat.Cut.Concentration.innovation_increment
#print axioms StableHeat.Cut.Concentration.innovation_event
#print axioms StableHeat.Cut.Concentration.innovation_martingale

