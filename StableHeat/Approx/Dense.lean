import StableHeat.Approx.Restrict

/-! Density of elementary predictable schedules in L¹. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r : ℝ} {F G : Field Ω} {b : Prop} {N : Noise a P ℱ}

open Function
def window (a s t : ℝ) (n : ℕ) :=
  spanningSets (intensity a) n ∩ {p : Mark | p.1 ∈ Ioc s t}

lemma window_box (a s t n) : Box a s t (window a s t n) :=
  ⟨(measurableSet_spanningSets _ _).inter (measurable_fst measurableSet_Ioc),
    (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top _ _),fun _ h => h.2⟩

lemma window_dev {H : Ω × Mark → ℝ} {M : Measure (Ω × Mark)}
    (a) (hm : Measurable H) (hi : Integrable H M) (ht : ∀ q, q.2.1 ∉ Ioc s t → H q = 0) :
    Tendsto (fun n => dev M H ((Prod.snd ⁻¹' window a s t n).indicator H)) atTop (𝓝 0) := by
  let B := fun n => (Prod.snd ⁻¹' window a s t n : Set (Ω × Mark))
  have hB (n) : MeasurableSet (B n) := measurable_snd (window_box _ _ _ _).measurable
  have he : (∫⁻ _ : Ω × Mark, (0:ℝ≥0∞) ∂M) = 0 := by simp
  rw [← he]
  refine tendsto_lintegral_of_dominated_convergence (F := fun n x => ‖H x-(B n).indicator H x‖ₑ)
    (fun x => ‖H x‖ₑ) (fun n => (hm.sub (hm.indicator (hB n))).eNorm)
    (fun n => ae_of_all _ fun x => ?_) (hasFiniteIntegral_iff_eNorm.mp hi.2).ne
      (ae_of_all _ fun x => ?_)
  · by_cases h : x ∈ B n <;> simp [h]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_spanningSets (intensity a) x.2] with n hn
    by_cases h : x.2.1 ∈ Ioc s t
    · simp [show x ∈ B n from ⟨hn,h⟩]
    · simp [show x ∉ B n from fun e => h e.2,ht x h]

theorem Known.dense [IsProbabilityMeasure P] (h : Known ℱ F) (hs : 0 ≤ s) (ht : s ≤ t)
    (hi : Integrable (uncurry F) (P.prod (intensity a)))
    (hu : ∀ ω p, p.1 ∉ Ioc s t → F ω p = 0) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ G, Plan a ℱ t s G ∧ dev (P.prod (intensity a)) (uncurry F) (uncurry G) < ε := by
  obtain ⟨n,hn⟩ := ((window_dev a h.meas hi (s := s) (t := t)
    (fun q => hu q.1 q.2)).eventually (gt_mem_nhds (ENNReal.half_pos he.ne'))).exists
  have hb := window_box a s t n
  obtain ⟨G,hG,hg⟩ := h.box hs ht hb hi (ENNReal.half_pos he.ne')
  exact ⟨G,hG,lt_of_le_of_lt (dev_tri _ h.meas (h.meas.indicator
    (measurable_snd hb.measurable)) (uncurry G)) ((ENNReal.add_lt_add
      (show _ < ε/2 from hn) hg).trans_eq (ENNReal.add_halves _))⟩

end StableHeat.Poisson
