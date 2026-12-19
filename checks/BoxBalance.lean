import checks.TransportBox

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q Q' : Measure Ω} 
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω}
  {M : Ω → Measure Mark} {D₀ : Set Mark} {K F : Ω × Mark → ℝ≥0∞}
  {B : ℝ≥0∞} {A : Set Ω} {Z : ℝ → Ω → ℝ≥0∞} {n j : ℕ}
open Joint
variable {ρ β W : Ω × Mark → ℝ≥0∞}

/-- The mark law on (0,t], tested against all nonnegative predictable
fields on finite-intensity sets. -/
structure Balance (N : Noise a P ℱ) (Q : Measure Ω) (t : ℝ)
    (ρ : Ω × Mark → ℝ≥0∞) : Prop where
  time : 0 ≤ t
  ac : Q ≪ P
  meas : MarkTest ℱ ρ
  finite : ∀ D, Box a 0 t D → (∫⁻ w, N.N w D ∂Q) ≠ ∞
  swap : ∀ D, Box a 0 t D → ∀ K, MarkTest ℱ K →
    (∫⁻ w, tally N.N D K w ∂Q) = ∫⁻ w, tally (fun _ => intensity a) D (ρ * K) w ∂Q

lemma first_balance [IsProbabilityMeasure P] (N : Noise a P ℱ) (ht : 0 ≤ t) :
    Balance N P t 1 := by
  refine ⟨ht,Measure.AbsolutelyContinuous.rfl,measurable_const,
    fun D hd => ?_,fun D hd K hK => ?_⟩
  · rw [count_total N ht hd]
    exact hd.finite.ne
  rw [one_mul]
  exact (window_compensation N le_rfl ht hd hK.predict_meas).2.trans
    (lintegral_prod K hK.meas.aemeasurable)

lemma Balance.transfer_finite (C₀ : Balance N Q t ρ) (Lw : PastLaw Q Q' ℱ t Z)
    (hd : Box a 0 t D₀) : (∫⁻ w, N.N w D₀ ∂Q') ≠ ∞ := by
  obtain ⟨C,hC,hZ⟩ := Lw.bound
  have hm := (count_reader N).observable Lw.time hd
  rw [Lw.test (right_mem_Icc.mpr Lw.time) hm]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae (hZ.mono fun w hw =>
    mul_le_mul' (hw _ (right_mem_Icc.mpr Lw.time)) le_rfl))
  rw [lintegral_const_mul' _ _ hC.ne]
  exact ENNReal.mul_ne_top hC.ne (C₀.finite _ hd)

lemma tally_congr {G : Ω × Mark → ℝ≥0∞} (hd : Box a 0 t D₀)
    (he : ∀ᵐ w ∂Q, ∀ᵐ p ∂M w, p.1 ∈ Ioc 0 t → F (w,p) = G (w,p)) :
    (∫⁻ w, tally M D₀ F w ∂Q) = ∫⁻ w, tally M D₀ G w ∂Q := by
  apply lintegral_congr_ae
  filter_upwards [he] with w hw
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hw,ae_restrict_mem hd.measurable] with p hp hs
  exact hp (hd.time _ hs)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.first_balance
#print axioms StableHeat.Growth.Sampling.Balance.transfer_finite
#print axioms StableHeat.Growth.Sampling.tally_congr

