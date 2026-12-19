import checks.ExitGrid

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The mass-exit term of (4.9) under every second density satisfying
the deterministic stopped bound. No independence between the two
observations and the mass process is postulated under the changed law. -/
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}

variable {F : (ℝ × ℝ) × Ω → ℝ≥0∞}
local notation "Mₜ" => capital X Y
local notation "Q₀" => shifted P X Y z
local notation "G₀" => Laplace.jointLaw P X Y μ η a z h
local notation "H₀" => Measure.withDensity (Laplace.jointLaw P X Y μ η a z h) F

theorem continuous_consumption (q : Share H z) (hp : p a < 10/9) (hc : Envelope a C)
    (hh : 0 < h) (hn : 0 < Laplace.normGap μ η a z h)
    (hf : PriceControl G₀ F Mₜ z k)
    [IsFiniteMeasure H₀] :
    NullMeasurableSet (beforeEnd Mₜ z k) H₀ ∧
    (H₀).real (beforeEnd Mₜ z k) ≤ 80*C/Laplace.normGap μ η a z h *
      (Q₀).real {w | ∃ r ∈ Icc (0:ℝ) 1, exp k*z < Mₜ r w} := by
  classical
  let _ := q.prob
  let E (I : Finset ℚ) :=
    ⋃ r ∈ I.image (checkTime 0 1), tested r (crossing Mₜ z k r)
  have hi (I : Finset ℚ) (r) (hr : r ∈ I.image (checkTime 0 1)) : r ∈ Icc (0:ℝ) 1 := by
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hr
    exact check_mem zero_le_one q
  have hm : MeasurableSet (⋃ I, E I) := MeasurableSet.iUnion fun I =>
    Finset.measurableSet_biUnion _ fun r hr => tested_meas _ (ℱ.le _ _
      (Share.crossing_read H (hi I r hr).1 _ _))
  have hd : H₀ ≪ sample.prod P :=
    (withDensity_absolutelyContinuous _ F).trans (withDensity_absolutelyContinuous _ _)
  have he : beforeEnd Mₜ z k =ᵐ[H₀] ⋃ I, E I := by
    apply hd.ae_le
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae Laplace.rectangle,
      Measure.quasiMeasurePreserving_snd.ae (H.high.cadlag.and H.low.cadlag)] with b hb hw
    constructor
    · intro hc
      obtain ⟨u,hu,hv⟩ := dense_hit (capital_right hw.1 hw.2) hb.1.2 hc
      exact mem_iUnion.mpr ⟨{u},mem_iUnion₂.mpr
        ⟨_,Finset.mem_image_of_mem _ (Finset.mem_singleton_self u),hu,hv⟩⟩
    intro hw
    obtain ⟨I,hI⟩ := mem_iUnion.mp hw
    obtain ⟨r,hr,ht,he⟩ := mem_iUnion₂.mp hI
    exact ⟨r,⟨(hi I r hr).1,ht⟩,he⟩
  refine ⟨⟨_,hm,he⟩,?_⟩
  rw [measureReal_congr he]
  have hu : Monotone E := by
    intro I K h w hw
    obtain ⟨r,hr,hω⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨r,Finset.image_mono _ h hr,hω⟩
  refine le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop (μ := H₀) hu)) (Eventually.of_forall fun I =>
      (finite_consumption q hp hc hh hn hf _ (hi I)).trans ?_)
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_)
    (div_nonneg (mul_nonneg (by norm_num) hc.1.le) hn.le)
  intro w hw
  obtain ⟨r,hr,hω⟩ := mem_iUnion₂.mp hw
  exact ⟨r,hi I r hr,hω⟩

theorem mass_exit (q : Share H z) (hd : Roof a D) (hz : z ≤ 1)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hc : Envelope a C)
    (hf : PriceControl G₀ F Mₜ z k) [IsFiniteMeasure H₀]
    (h₀ : 0 < k) (hk : k+1 ≤ b)
    (hl : (∫ w, min b (log (Mₜ 1 w / z)) ∂Q₀) ≤ L) :
    (H₀).real (beforeEnd Mₜ z k) ≤
      (80*C/Laplace.floorGap a R D)*((L+1/exp 1)/k) := by
  have he := (Laplace.normalize q hd hz hy hm hw.step).2.1
  have hv := Laplace.floor_pos H.ha hd R
  have hu := hv.trans_le he
  have hj := mul_nonneg (by norm_num : (0:ℝ) ≤ 80) hc.1.le
  refine (continuous_consumption q hw.power hc hw.step.1 hu hf).2.trans ?_
  exact mul_le_mul (div_le_div_of_nonneg_left hj hv he) (q.upward_exit h₀ hk hl).2
    measureReal_nonneg (div_nonneg hj hv.le)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.continuous_consumption
#print axioms StableHeat.Growth.Sampling.mass_exit

