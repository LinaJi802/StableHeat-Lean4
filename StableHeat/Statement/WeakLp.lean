import StableHeat.Statement.NoiseIntegral

/-! Equation (weakLp), including the assertion for a predictable
integrand allowed to depend on the mark size. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Filter Topology SPDE HalfLine Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a : ℝ} {N : Rain a P 𝓖} {H : SpaceDensity Ω} {T : ℝ≥0}
  {I J : ℝ≥0 → Ω → ℝ} {F : Poisson.Field Ω}

def B_T (P : Measure Ω) (a : ℝ) (T : ℝ≥0) (H : SpaceDensity Ω) :=
  ∫⁻ w, ∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ y, ENNReal.ofReal (|H s.toNNReal w y|^a) ∂volume ∂volume ∂P

abbrev Marked (Ω : Type*) := ℝ≥0 → Ω → ℝ → ℝ → ℝ

def PredictableMarked (𝓖 : Filtration ℝ≥0 m) (G : Marked Ω) :=
  Measurable[𝓖.predictable.prod inferInstance] (fun q : (ℝ≥0 × Ω) × (ℝ × ℝ) =>
    G q.1.1 q.1.2 q.2.1 q.2.2)

def marked (G : Marked Ω) (w : Ω) (p : Mark) := G p.1.toNNReal w p.2.1 p.2.2

def linear (H : SpaceDensity Ω) (w : Ω) (p : Mark) := H p.1.toNNReal w p.2.1 * p.2.2

lemma marked_known {G : Marked Ω} (hg : PredictableMarked 𝓖 G) :
    Known (extendTime 𝓖) (marked G) := by
  let _ := predict (extendTime 𝓖)
  let _ := pred (extendTime 𝓖)
  let _ := 𝓖.predictable
  exact Measurable.comp hg (((pred_clip 𝓖).comp (predict_time _)).prodMk (predict_mark _).snd)

def MaximalBounds (P : Measure Ω) (a : ℝ) (T : ℝ≥0) (H : SpaceDensity Ω) (I : ℝ≥0 → Ω → ℝ) :=
  (∀ v > 0, P.real {w | v < noiseSup I T w} ≤
    min 1 (4^a*v^(-a)*(B_T P a T H).toReal)) ∧
  Integrable (noiseSup I T) P ∧
  (∫ w, noiseSup I T w ∂P) ≤ (1+4^a/(a-1))*(B_T P a T H).toReal^(1/a)

variable [IsProbabilityMeasure P]

theorem controlled_weakLp (N : Rain a P 𝓖) (ha : a ∈ Ioo (1:ℝ) 2)
    (h : PredictableDensity 𝓖 H) (hi : B_T P a T H < ∞)
    (hf : Known (extendTime 𝓖) F) (hb : Controlled P a T F (fun t => H t.toNNReal)) :
    (∃ I, CompensatedOn N F T I) ∧
    ∀ I, CompensatedOn N F T I → MaximalBounds P a T H I := by
  have hh := predictable_iff.mp h
  obtain ⟨V,hV⟩ := controlled_process N.extend.toNoise ha T.coe_nonneg hh hi hf hb
  refine ⟨⟨_,CompensatedOn.of_realTime hV⟩,fun I hI => ?_⟩
  rw [MaximalBounds,noiseSup_eq]
  exact ⟨fun _ hv => hI.realTime.tail ha T.coe_nonneg hh hi hf hb hv,
    hI.realTime.mean ha T.coe_nonneg hh hi hf hb⟩

theorem weakLp_marked (N : Rain a P 𝓖) (ha : a ∈ Ioo (1:ℝ) 2)
    (h : PredictableDensity 𝓖 H) (hi : B_T P a T H < ∞)
    {G : Marked Ω} (hg : PredictableMarked 𝓖 G)
    (hb : ∀ t ∈ Ioc 0 T, ∀ w y, ∀ z > 0, |G t w y z| ≤ z * |H t w y|) :
    (∃ I, CompensatedOn N (marked G) T I) ∧
    ∀ I, CompensatedOn N (marked G) T I → MaximalBounds P a T H I := by
  apply controlled_weakLp N ha h hi (marked_known hg)
  have he : ∀ᵐ p ∂(volume : Measure ℝ).prod (nu a), 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)
  have hz : ∀ᵐ p ∂intensity a, 0 < p.2.2 := Measure.quasiMeasurePreserving_snd.ae he
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hz] with q hq ht
  have ht' : q.2.1.toNNReal ∈ Ioc 0 T :=
    ⟨Real.toNNReal_pos.mpr ht.1,Real.toNNReal_le_iff_le_coe.mpr ht.2⟩
  simpa only [marked,linearField,abs_mul,abs_of_pos hq,mul_comm q.2.2.2] using
    hb _ ht' q.1 q.2.2.1 _ hq

theorem weakLp (N : Rain a P 𝓖) (ha : a ∈ Ioo (1:ℝ) 2)
    (h : PredictableDensity 𝓖 H) (hi : B_T P a T H < ∞) :
    (∃ I, CompensatedOn N (linear H) T I) ∧
    ∀ I, CompensatedOn N (linear H) T I →
    (∀ v > 0, P.real {w | v < noiseSup I T w} ≤ min 1 (4^a*v^(-a)*(B_T P a T H).toReal)) ∧
    Integrable (noiseSup I T) P ∧
    (∫ w, noiseSup I T w ∂P) ≤ (1+4^a/(a-1))*(B_T P a T H).toReal^(1/a) :=
  controlled_weakLp N ha h hi (linearField_known (predictable_iff.mp h))
    (ae_of_all _ fun _ _ => le_rfl)

end StableHeat.Statement
