import StableHeat.Recode.Bins

/-! Separating the future from an arbitrary measurable record of the past. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}
open Cloud (World base flow noise bins mbins)
variable [IsProbabilityMeasure P]

def early (t : ℝ) (ν : Measure Mark) := ν.restrict {p | p.1 ∈ Ioc 0 t}

lemma early_zero (m) : early 0 m = 0 := by simp [early]

lemma maddMeasures : Measurable (fun p : Measure Mark × Measure Mark => p.1 + p.2) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [add_apply]
  exact ((Measure.measurable_coe hB).comp measurable_fst).add
    ((Measure.measurable_coe hB).comp measurable_snd)

namespace Rain
variable (R : Rain a P ℱ)

omit [IsProbabilityMeasure P] in
lemma early_meas (ht : 0 ≤ t) : Measurable[ℱ t] (early t ∘ R.N) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [early,comp_apply,Measure.restrict_apply hB]
  exact R.adapted ht _ (hB.inter (measurable_fst measurableSet_Ioc)) (fun _ h => h.2)

omit [IsProbabilityMeasure P] in
lemma split (t : ℝ) : ∀ᵐ w ∂P, early t (R.N w) + later t (R.N w) = R.N w := by
  filter_upwards [R.support] with w hw
  have e : early t (R.N w) = (R.N w).restrict (after t)ᶜ := by
    apply Measure.restrict_congr_set
    filter_upwards [hw] with p hp
    exact ⟨fun hx => not_lt.mpr hx.2,fun hx => ⟨hp.1,le_of_not_gt hx⟩⟩
  rw [e,add_comm]
  exact Measure.restrict_add_restrict_compl (after_meas _)

lemma freeze {E : Type*} [MeasurableSpace E] {X : Ω → E} (ht : 0 ≤ t)
    (hx : Measurable[ℱ t] X) {p : E → Measure Mark → Prop}
    (hm : MeasurableSet {z : E × Measure Mark | p z.1 z.2})
    (h : ∀ᵐ w ∂P, p (X w) (later t (R.N w))) : ∃ ν, ∀ᵐ w ∂P, p (X w) ν := by
  let Y := later t ∘ R.N
  have hX := hx.mono (ℱ.le t) le_rfl
  have hY : Measurable Y := (later_meas t).comp R.measurable
  have hi : P.map (fun w => (X w,Y w)) = (P.map X).prod (P.map Y) := by
    refine (Measure.prod_eq ?_).symm
    intro U V hU hV
    rw [Measure.map_apply (hX.prodMk hY) (hU.prod hV),Measure.map_apply hX hU,Measure.map_apply hY hV]
    have hf := R.future t ht
    rw [Indep_iff] at hf
    exact hf _ _ (hx hU)
      (MeasurableSpace.measurableSet_comap.mpr ⟨V,hV,rfl⟩)
  have hj : ∀ᵐ z ∂(P.map X).prod (P.map Y), p z.1 z.2 := by
    rw [← hi,ae_map_iff (hX.prodMk hY).aemeasurable hm]
    exact h
  have hk := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hj)
  obtain ⟨w,hw⟩ := (ae_of_ae_map hY.aemeasurable hk).exists
  exact ⟨Y w,ae_of_ae_map hX.aemeasurable hw⟩

end Rain

end StableHeat.Counting

