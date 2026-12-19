import checks.ConditionalVariance
import checks.OrthogonalRise
import checks.OptionalLimit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]
open Growth.SourceStop

/-- Accumulate the increment only on (s,t]. -/
def rise (I : ℝ → Ω → ℝ) (s t v : ℝ) (w : Ω) :=
  I (min v t) w - I (min v s) w

def balance (R : Rain a P ℱ) (d : ℝ) (μ : SPDE.State) (I : ℝ → Ω → ℝ)
    (s t v : ℝ) (w : Ω) :=
  rise I s t v w ^ 2 - Cut.err a d * (min v t - min v s) * wealth R d μ (min v t) w

omit m [IsProbabilityMeasure P] in
lemma stopped_right_limit {f : ℝ → ℝ} (hf : IsRightContinuous (fun q => f (max q 0))) :
    IsRightContinuous (fun q => f (min (max q 0) t)) := by
  intro q
  change Tendsto _ (𝓝[>] q) (𝓝 (f (min (max q 0) t)))
  rcases lt_or_ge (max q 0) t with h|h
  · rw [min_eq_left h.le]
    refine (hf q).tendsto.congr' ?_
    have hh : Tendsto (fun q : ℝ => max q 0) (𝓝[>] q) (𝓝 (max q 0)) :=
      (continuous_id.max continuous_const).continuousWithinAt
    filter_upwards [hh.eventually (ge_mem_nhds h)] with r hr
    rw [min_eq_left hr]
  rw [min_eq_right h]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [min_eq_right (h.trans (max_le_max (le_of_lt hr) le_rfl))]

lemma rise_measurable (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hv : 0 ≤ v) :
    Measurable[ℱ v] (rise I s t v) :=
  ((hi.adapted _ ⟨le_min hv (hs.trans hst),(min_le_right ..).trans (ht.trans (by norm_num))⟩).mono
    (ℱ.mono (min_le_left ..)) le_rfl).sub
  ((hi.adapted _ ⟨le_min hv hs,(min_le_right ..).trans (hst.trans (ht.trans (by norm_num)))⟩).mono
    (ℱ.mono (min_le_left ..)) le_rfl)

lemma rise_right (hi : IntegralOn R.toNoise (bare R d μ) 3 I) :
    ∀ᵐ w ∂P, IsRightContinuous (fun v => rise I s t (max v 0) w) := by
  filter_upwards [hi.cadlag] with w hw v
  exact (stopped_right_limit (f := fun q => I q w) (t := t) hw.isRightContinuous v).sub
    (stopped_right_limit (f := fun q => I q w) (t := s) hw.isRightContinuous v)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.rise
#print axioms Manuscript.Mesh.balance
#print axioms Manuscript.Mesh.stopped_right_limit
#print axioms Manuscript.Mesh.rise_measurable
#print axioms Manuscript.Mesh.rise_right

