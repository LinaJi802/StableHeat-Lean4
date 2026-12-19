import checks.CompensatedCompletion

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s r t T x y v B C L : ℝ} {N : Noise a P ℱ} {f : StableHeat.Mark → ℝ}
  {F G H : Poisson.Field Ω} {X U V W Y Z : Ω → ℝ} {A D : Set Ω} {b : Prop}
  {I : ℝ → Ω → ℝ}
variable [IsProbabilityMeasure P]

theorem peak_tail (hi : IntegralOn N F T I) (hT : 0 ≤ T)
    (hc : FiniteCost P a ℱ (segmentField F 0 T)) (hv : 0 < v) :
    v * P.real {w | v < peak I T w} ≤ ∫ w in {w | v < peak I T w}, |I T w| ∂P := by
  have he (s) (hs : s ∈ Icc 0 T) :
      IsIntegral N False 0 s (segmentField (segmentField F 0 T) 0 s) (I s) := by
    apply (hc.integral_iff le_rfl hs.1).mp
    rw [segment_iterate _ le_rfl hs.2]
    exact hi.fixed _ hs
  have hy := he T ⟨hT,le_rfl⟩
  have hh := peak_event hi.cadlag hT v
  rw [measureReal_def,measure_congr hh,setIntegral_congr_set hh]
  exact grid_bound (grid_count T) ((grid_times hT).trans Icc_subset_Ici_self)
    (fun _ ht => hi.adapted _ (grid_times hT ht)) hy.centered.1 (fun _ ht =>
      hc.conditional (he _ (grid_times hT ht)) hy (grid_times hT ht).1 (grid_times hT ht).2) hv

theorem integral_on_isometry (hi : IntegralOn N F T I) (hT : 0 ≤ T)
    (hm : Known ℱ F)
    (hf : MemLp (uncurry (segmentField F 0 T)) 2 (P.prod (StableHeat.intensity a))) :
    MemLp (I T) 2 P ∧ (∫ w, I T w ^ 2 ∂P) =
      ∫ q, squareField (segmentField F 0 T) q ∂P.prod (StableHeat.intensity a) :=
  local_isometry (hi.fixed T ⟨hT,le_rfl⟩).toLocal le_rfl hT (hm.segment _ _) hf
    (fun _ _ hp => ite_eq_right hp)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.peak_tail
#print axioms Manuscript.Mesh.integral_on_isometry

