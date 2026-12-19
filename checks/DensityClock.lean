import checks.MassClock

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Null sets of physical time remain null in the logarithmic clock.
For almost every path, this works simultaneously for every permitted
choice of h and t. In particular the change of density does not require
picking an exceptional set of space-time centres. -/

lemma time_of_age (hw : Wide a h) (ht : t ∈ Icc (1/2:ℝ) 1)
    (hs : s ∈ Icc 0 (spanTime h t)) :
    readTime h t (age h t s) = s := by
  have hv := hw.actual ht hs
  have h₁ : 0 < t+h := by linarith [ht.1,hw.step.1]
  have h₂ : 0 < t+h-age h t s := by linarith [hv.1.2,hw.step.1]
  rw [readTime,log_div h₁.ne' h₂.ne',hv.2,sub_sub_cancel]

lemma ae_reclock (hw : Wide a h) (ht : t ∈ Icc (1/2:ℝ) 1)
    {q : ℝ → Prop} (hq : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1), q s) :
    ∀ᵐ s ∂volume, s ∈ Icc 0 (spanTime h t) → q (age h t s) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc,ae_restrict_iff' measurableSet_Icc] at hq
  let A := {r | r ∈ Icc (0:ℝ) t ∧ ¬ q r}
  have hA : volume A = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hq)
    rintro r ⟨hr,hq'⟩ hv
    exact hq' (hv ⟨hr.1,hr.2.trans ht.2⟩)
  have hd : DifferentiableOn ℝ (readTime h t) A := by
    intro r hr
    have h₁ : 0 < t+h := by linarith [ht.1,hw.step.1]
    have h₂ : 0 < t+h-r := by linarith [hr.1.2,hw.step.1]
    exact (((differentiableAt_const _).div (differentiableAt_const _ |>.sub
      differentiableAt_id) h₂.ne').log (div_pos h₁ h₂).ne').differentiableWithinAt
  apply ae_iff.mpr
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hA)
  intro s hs
  obtain ⟨ht',hv⟩ := not_imp.mp hs
  exact ⟨age h t s,⟨(hw.actual ht ht').1,hv⟩,time_of_age hw ht ht'⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}

def OnPath (X Y : Path Ω) (u v : Density Ω) (w : Ω) : Prop :=
  (∀ s ∈ Icc (0:ℝ) 1, (Y s w : Measure ℝ) ≤ (X s w : Measure ℝ)) ∧
    ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1),
      Represents (X s w) (u s w) ∧ Represents (Y s w) (v s w)

omit [IsProbabilityMeasure P] in
theorem path_regular (H : Twin N μ η X Y u u') :
    ∀ᵐ w ∂P, OnPath X Y u u' w := by
  filter_upwards [H.order,Measure.ae_ae_of_ae_prod
    ((H.high.slices le_rfl).and (H.low.slices le_rfl))] with w hw hs
  exact ⟨hw,hs⟩

omit m in
lemma OnPath.zoom {w : Ω} (hω : OnPath X Y u u' w)
    (hw : Wide a h) (ht : t ∈ Icc (1/2:ℝ) 1) :
    ∀ᵐ τ ∂volume, τ ∈ Icc 0 (spanTime h t) →
      let s := age h t τ
      Scene (u s w) (u' s w) ∧
      ∀ V, difference (X s w) (Y s w) V = spread V (u s w) (u' s w) := by
  filter_upwards [ae_reclock hw ht hω.2] with τ hτ he
  obtain ⟨hu,hv⟩ := hτ he
  have hs := Icc_subset_Icc_right ht.2 (hw.actual ht he).1
  exact ⟨scene_of hu hv (hω.1 _ hs),fun V => by rw [difference,hu.eval,hv.eval,spread]⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.time_of_age
#print axioms StableHeat.Growth.Sampling.ae_reclock
#print axioms StableHeat.Growth.Sampling.path_regular
#print axioms StableHeat.Growth.Sampling.OnPath.zoom

