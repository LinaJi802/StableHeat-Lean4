import checks.SpaceTimeTail

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma positive_layer {Y : Ω → ℝ} (hm : Measurable Y) (c : ℝ) :
    (∫⁻ w, ENNReal.ofReal (max (Y w - c) 0) ∂P) =
      ∫⁻ v in Ioi c, P {w | v < Y w} := by
  have hp : Measurable (fun w => max (Y w - c) 0) :=
    (hm.sub measurable_const).max measurable_const
  rw [lintegral_eq_lintegral_meas_lt P (f := fun w => max (Y w - c) 0) (ae_of_all _ fun _ => le_max_right _ _) hp.aemeasurable,
    ← lintegral_indicator measurableSet_Ioi,← lintegral_indicator measurableSet_Ioi]
  conv_rhs => rw [← lintegral_add_right_eq_self _ c]
  exact lintegral_congr fun v => by
    by_cases h : 0 < v
    · rw [indicator_of_mem (show v ∈ Ioi (0:ℝ) from h),
        indicator_of_mem (show v+c ∈ Ioi c from lt_add_of_pos_left _ h)]
      exact congrArg P (Set.ext fun w => by
        simp only [mem_ofPred_eq,lt_max_iff,not_lt.mpr h.le,or_false,lt_sub_iff_add_lt])
    rw [indicator_of_notMem (show v ∉ Ioi (0:ℝ) from h),indicator_of_notMem
      (show v+c ∉ Ioi c from not_lt.mpr (add_le_of_nonpos_left (not_lt.mp h)))]

lemma excess_layer {Y : Ω → ℝ} (hm : Measurable Y) (ha : 1 < a)
    (hc : 0 < c) (hb : 0 ≤ C) (he : ∀ v > c, P.real {w | v < Y w} ≤ C*v^(-a)) :
    Budget P (fun w => max (Y w - c) 0) (C*c^(1-a)/(a-1)) := by
  have hh := sub_pos.mpr ha
  refine Budget.of_cap ((hm.sub measurable_const).max measurable_const)
    (ae_of_all _ fun _ => le_max_right _ _) (by positivity) ?_
  rw [positive_layer hm, ← Poisson.power_tail ha hb hc]
  apply setLIntegral_mono' measurableSet_Ioi
  intro v hv
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (he v hv)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.positive_layer
#print axioms Manuscript.Mesh.excess_layer

