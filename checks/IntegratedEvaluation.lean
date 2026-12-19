import checks.ShockIntegral

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

variable {τ : Ω → ℝ} {ρ : Ω × Mark → ℝ≥0∞}
open Joint

def prev (X : Path Ω) (d : Surface) (q : Ω × ℝ) := previousEval X d q.2 q.1

lemma prev_meas (H : Segment N μ X ξ T)
    (ha : a ∈ Ioo (1:ℝ) 2) (hd : Measurable (Function.uncurry d)) : Measurable (prev X d) := by
  have hm : MarkReal ℱ (allocate (prev X d)) :=
    allocate_mark (X₀ := previousEval X d) (earlier_eval H ha hd)
  rw [← pace_allocate ha (prev X d)]
  exact pace_meas a hm.meas

omit m in
lemma prev_bound {q : Ω × ℝ}
    (hq : Represents (preState X (q.2,q.1)) (ξ q.2 q.1))
    (hd : Measurable (Function.uncurry d)) (hn : ∀ x, |d q.2 x| ≤ B) :
    ‖prev X d q‖ ≤ B * total (ξ q.2 q.1) := by
  have hw : Measurable (d q.2) := hd.comp (measurable_const.prodMk measurable_id)
  rw [Real.norm_eq_abs,prev,previousEval,hq.eval]
  exact hq.slice.bound ⟨hw,B,hn⟩ hn

lemma prev_int [IsProbabilityMeasure P] (H : Segment N μ X ξ T)
    (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ T)
    (hd : Measurable (Function.uncurry d))
    (hb : ∀ s ∈ Icc (0:ℝ) T, ∀ x, |d s x| ≤ B) : Integrable (prev X d) (clock P 0 T) := by
  have hme := prev_meas H ha hd
  apply ((H.total_integrable le_rfl).const_mul B).mono' hme.aestronglyMeasurable
  filter_upwards [clock_time P 0 T,clock_represents H ha ht] with q hr hq
  exact prev_bound (q := q) (X := X) (ξ := ξ) hq hd (hb _ (Ioc_subset_Icc_self hr))

lemma Transit.source_int [IsProbabilityMeasure P] (hf : Transit T f d)
    (H : Segment N μ X ξ T) (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ T) :
    Integrable (prev X (fun s => Growth.source a (f s))) (clock P 0 T) ∧
      Integrable (prev X d) (clock P 0 T) := by
  obtain ⟨F,D,hF,he⟩ := hf.mild
  obtain ⟨B,_,hb⟩ := hF.base.bound
  obtain ⟨C,_,hc⟩ := hF.term.bound
  constructor
  · apply prev_int H ha ht (B := B^a) (d := fun s => Growth.source a (f s)) (hf.meas.pow_const a)
    intro s hs x
    have hp := (hf.data hs).nn x
    have hu := hb (T-s) x
    rw [← (he s hs).1,abs_of_nonneg hp] at hu
    exact (abs_of_nonneg (Real.rpow_nonneg hp a)).trans_le
      (Real.rpow_le_rpow hp hu (zero_le_one.trans ha.1.le))
  apply prev_int H ha ht hf.term (B := C)
  intro s hs
  rw [(he s hs).2]
  exact hc _

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.prev_int
#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.source_int

