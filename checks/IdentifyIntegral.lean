import checks.ZeroResidual

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
variable {Ω Δ E : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {P : Measure Ω} {Q : Measure Δ} {ℱ : Filtration ℝ m} {ℋ : Filtration ℝ m'}
  {a c T ε : ℝ} {φ : ℝ → ℝ} {μ : SPDE.State} {δ : ℕ → ℝ}
  {N : Noise a P ℱ} {F : Ω → Lone T} {R : Rain a Q ℋ}
  {ρ : ProbabilityMeasure E} {ρs : ℕ → ProbabilityMeasure E}
  {V : E → Lone T} {Y : E → Measure StableHeat.Mark}
  {l : ℕ}
variable [IsProbabilityMeasure Q]
variable [IsProbabilityMeasure P]
variable {u : SPDE.Density Ω} {I : ℝ → Ω → ℝ}

theorem PairLaws.path_limit (h : PairLaws R μ δ F N ρs ρ V Y) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hp : PastField ℱ F) (hu : Reading P ℱ u F) (hφ : SPDE.Test φ)
    (hi : IntegralOn N (tested a φ u) T I) :
    (fun w => profileDiff μ φ (F w)) =ᵐ[P] integralPath T I := by
  have hb := HalfLine.supNorm_bound hφ
  have hm := h.field_meas
  have he := (h.norm_budget ha hT).int
  choose K hk using delayed_process N ha hT hφ.meas hb hp hm hu.pos he
  let q := fun l w => loss a μ φ l (F w,N.N w)
  let e := fun l => peak (I-K l) T
  have hq (l) : Integrable (q l) P :=
    clipped_int ((loss_meas (zero_lt_one.trans ha.1) μ hT hφ l).comp
      (hm.prodMk (noise_meas N))) (fun _ => loss_range _ _ _ _ _ _)
  have hc (l) : Integrable (e l) P :=
    (history_error ha hT hφ.meas hb hu hp hm he hi (hk l)).int
  refine zero_residual ((profileDiff_cont μ hT hφ).measurable.comp hm)
    (integralPath_meas hT hi) (f := fun l w => q l w + T*e l w)
    (fun l => (hq l).add (hc l |>.const_mul T)) ?_ ?_
  · intro l
    filter_upwards [hi.cadlag,(hk l).cadlag,integralPath_ae hT hi,
      grid_path ha hφ.meas hb hp hT (hk l)] with w h₁ h₂ h₃ h₄
    exact (clipped_triangle _ (assembled a T l (F w,cellVector a T l φ (N.N w))) _).trans
      (add_le_add le_rfl (peak_time hT h₁ h₂ h₃ h₄))
  have hl := (h.loss_vanish ha hT hφ).add
    ((history_error_limit ha hT hφ.meas hb hu hp hm he hi hk).const_mul T)
  rw [mul_zero,add_zero] at hl
  refine hl.congr' (Eventually.of_forall fun l => ?_)
  change (∫ w, q l w ∂P) + T * (∫ w, e l w ∂P) = ∫ w, q l w + T * e l w ∂P
  rw [integral_add (hq l) ((hc l).const_mul T),integral_const_mul]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.PairLaws.path_limit

