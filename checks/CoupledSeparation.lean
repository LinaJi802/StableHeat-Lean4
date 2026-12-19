import checks.UndoSpatialCenter
import checks.DivergenceDuration
import StableHeat.HalfLine.Witness

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

namespace Coupled
set_option synthInstance.maxSize 512
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t T ε d e ξ : ℝ} {R : Rain a P ℱ} {δ η : ℕ → ℝ} {μ : SPDE.State}
  {i j n : ℕ} {κ : ℕ → ℕ}

open HalfLine Statement

theorem separation (ha : a ∈ Ioo (1:ℝ) 2) (hl : eigenvalue a < 1) (hμ : μ ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : HalfLine.Rain a P 𝓖)
      (X Y : Process Ω) (u v : SpaceDensity Ω),
      WeakEquation N μ X u ∧ WeakEquation N μ Y v ∧
      P.map (fun w t => X t w) = P.map (fun w t => Y t w) ∧
      0 < (∫ s in Icc (1:ℝ) 3, P.real {w | X s.toNNReal w ≠ Y s.toNNReal w}) ∧
      (∫ w, duration X Y w ∂P) =
        (∫ s in Icc (1:ℝ) 3, P.real {w | X s.toNNReal w ≠ Y s.toNNReal w}) ∧
      0 < P.real {w | 0 < duration X Y w} ∧
      ∃ ξ > 0, ξ ≤ P.real {w | ξ ≤ |integrated X w - integrated Y w|} := by
  change Manuscript.Λ a < 1 at hl
  rw [Manuscript.Projection.raw_lambda ha] at hl
  obtain ⟨Ω,m,P,hP,ℱ,N,X,Y,u,v,hx',hy',hm,hn,ξ,hξ,hξ'⟩ := signed_gap_translated ha hl hμ
  have h := hξ'.trans_eq (signed_probability ha hx' hy' hm hn ξ).symm
  have hx := restrict_solution (R := Counting.toRain N) ((Paper.weakSolution_iff ha).mpr hx')
  have hy := restrict_solution (R := Counting.toRain N) ((Paper.weakSolution_iff ha).mpr hy')
  have hi := positive_duration hm hn hξ h
  have ht := Paper.expected_duration (P := P) (X := X) (Y := Y) hm hn
  have hj : (∫ s in Icc (1:ℝ) 3, P.real
      {w | X s.toNNReal w ≠ Y s.toNNReal w}) =
      ∫ s in Icc (1:ℝ) 3, P.real {w | X s w ≠ Y s w} := by
    refine setIntegral_congr_fun measurableSet_Icc (fun t hv => ?_)
    simp only [Real.coe_toNNReal _ (zero_le_one.trans hv.1)]
  refine ⟨_,_,_,inferInstance,_,_,_,_,_,_,(weakEquation_iff ha).mpr hx,
    (weakEquation_iff ha).mpr hy,hx.same_law hy ha,hi.trans_eq hj.symm,?_,?_,ξ,hξ,?_⟩
  · simpa only [duration_eq] using ht.trans hj.symm
  · simpa only [duration_eq] using
      (Paper.duration_pos (X := X) (Y := Y) (hi.trans_eq ht.symm))
  simpa only [integrated_eq] using h

end Coupled

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Coupled.separation

