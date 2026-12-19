import StableHeat.Compensation.Window

/-! Compensation of arbitrary nonnegative predictable fields, without
assuming integrability or choosing the canonical probability space. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t : ℝ} {N : Noise a P ℱ} {D : Set Mark}
  {A : Set (Ω × Mark)} {H : Ω × Mark → ℝ≥0∞}

def blocks (a : ℝ) (n : ℕ) := window a 0 n n

lemma blocks_mono (a) : Monotone (blocks a) := by
  intro i j hij p hp
  exact ⟨monotone_spanningSets (intensity a) hij hp.1,hp.2.1,
    hp.2.2.trans (Nat.cast_le.mpr hij)⟩

lemma blocks_exhaust (a) : (⋃ i, blocks a i) = {p : Mark | 0 < p.1} := by
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact hi.2.1
  · intro hp
    exact ((eventually_mem_spanningSets (intensity a) p).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop p.1))).exists.imp fun _ h =>
        ⟨h.1,hp,h.2⟩

lemma blocks_integral (a) {ν : Measure Mark} (hp : ∀ᵐ p ∂ν, 0 < p.1) (f : Mark → ℝ≥0∞) :
    (∫⁻ p, f p ∂ν) = ⨆ n, ∫⁻ p in blocks a n, f p ∂ν := by
  rw [← setLIntegral_iUnion_of_directed f (blocks_mono a).directed_le,blocks_exhaust,
    Measure.restrict_eq_self_of_ae_mem hp]

theorem Noise.compensation (N : Noise a P ℱ) (h : Measurable[predict ℱ] H) :
    AEMeasurable (fun w => ∫⁻ p, H (w,p) ∂N.N w) P ∧
    (∫⁻ w, ∫⁻ p, H (w,p) ∂N.N w ∂P) = ∫⁻ q, H q ∂P.prod (intensity a) := by
  have hm := h.mono (predict_le ℱ) le_rfl
  have hu (n : ℕ) := window_compensation N le_rfl (Nat.cast_nonneg n) (window_box a 0 n n) h
  have he : (fun w => ∫⁻ p, H (w,p) ∂N.N w) =ᵐ[P] fun w => ⨆ n, rawWindow N (blocks a n) H w := by
    filter_upwards [N.support] with w hw
    exact blocks_integral a (hw.mono fun _ hp => hp.1) _
  have hk (w) : Monotone (fun n => rawWindow N (blocks a n) H w) :=
    fun _ _ h => lintegral_mono_set (blocks_mono a h)
  have ht : ∀ᵐ p ∂intensity a, 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hj (w) := blocks_integral a ht (fun p => H (w,p))
  have hi (n) : Measurable (fun w => ∫⁻ p in blocks a n, H (w,p) ∂intensity a) :=
    hm.lintegral_prod_right'
  have hl : Monotone (fun n w => ∫⁻ p in blocks a n, H (w,p) ∂intensity a) :=
    fun _ _ h _ => lintegral_mono_set (blocks_mono a h)
  refine ⟨(AEMeasurable.iSup (fun n => (hu n).1)).congr he.symm,?_⟩
  rw [lintegral_congr_ae he,lintegral_iSup' (f := fun n => rawWindow N (blocks a n) H) (fun n => (hu n).1) (ae_of_all _ hk),
    lintegral_prod H hm.aemeasurable]
  simp_rw [hj]
  rw [lintegral_iSup hi hl]
  exact iSup_congr fun n => (hu n).2.trans (lintegral_prod H hm.aemeasurable)

end StableHeat.Poisson
