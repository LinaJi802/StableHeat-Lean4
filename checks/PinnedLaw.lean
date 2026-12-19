import checks.GaussianFourth

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {a d s t r ξ c C L δ k R x m₀ : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {J i j : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
  {H : Twin N μ η X Y u v} {F : ℝ → ℝ≥0∞}

/-- Positive heat transport from a point, usable both for the continuum law
and for the finite activity approximation. -/
structure PinnedLaw (Q : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω) (ξ : ℝ) : Prop where
  ordered : ∀ᵐ w ∂Q, ∀ t ∈ Icc (0:ℝ) 1, (Y t w : Measure ℝ) ≤ X t w
  positive : ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ w ∂Q, 0 < capital X Y t w
  measurable : ∀ t ∈ Icc (0:ℝ) 1, ∀ F, Measurable F → AEMeasurable (normalizedPositive X Y F t) Q
  origin : ∀ t ∈ Icc (0:ℝ) 1, ∀ F, Measurable F →
    (∫⁻ w, normalizedPositive X Y F t w ∂Q) = positiveHeat t F ξ
  conditional : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ F, Measurable F →
    Q⁻[normalizedPositive X Y F t | ℱ s] =ᵐ[Q] normalizedPositive X Y (positiveHeat (t-s) F) s

omit [IsProbabilityMeasure P] in
lemma HeatPair.aemeas [IsProbabilityMeasure Q] (B : HeatPair P ℱ Q X Y m₀)
    (ht : t ∈ Icc (0:ℝ) 1) (hm : Measurable F) :
    AEMeasurable (normalizedPositive X Y F t) Q := by
  obtain ⟨V,hV⟩ := ascends hm
  exact (Measurable.iSup fun n =>
    ((B.read ht (hV.data n).toBB).mono (ℱ.le _) le_rfl).ennreal_ofReal).aemeasurable.congr
      (B.represent ht hV).symm

lemma Share.pinned_mean (W : Share H m₀) (hp : Pin μ η m₀ ξ)
    (ht : t ∈ Icc (0:ℝ) 1) (hf : Data f) :
    (∫ w, normalizedTest X Y f t w ∂shifted P X Y m₀) = Heat.P t f ξ := by
  let _ := W.prob
  have he := W.asPair.change_measure ht hf.toBB MeasurableSet.univ
  rw [H.diff_set le_rfl ht.1 ht.2 MeasurableSet.univ hf,Measure.restrict_univ,
    Measure.restrict_univ,sub_zero] at he
  have h0 : (fun w => difference (X 0 w) (Y 0 w) (Heat.P t f)) =ᵐ[P]
      fun _ => m₀ * Heat.P t f ξ := by
    filter_upwards [H.high.initial,H.low.initial] with w hX hY
    rw [hX,hY,hp _ (hf.propagate t)]
  rw [he,integral_congr_ae h0,integral_const,probReal_univ,one_smul,
    mul_div_cancel_left₀ _ W.positive.ne']

theorem Share.pinned (W : Share H m₀) (hp : Pin μ η m₀ ξ) :
    PinnedLaw (shifted P X Y m₀) ℱ X Y ξ := by
  let _ := W.prob
  refine ⟨W.asPair.orderQ,fun _ ht => W.backed.positive ht,
    fun _ ht _ hm => W.asPair.aemeas ht hm,?_,
    fun _ _ hs hst ht _ hm => W.positive_heat hs hst ht hm⟩
  intro t ht F hm
  obtain ⟨V,hV⟩ := ascends hm
  have he := W.asPair.set_sup ht hV univ
  simp only [Measure.restrict_univ] at he
  rw [lintegral_congr_ae (W.asPair.represent ht hV),he,(hV.heat t).sup ξ]
  refine iSup_congr fun n => congrArg ENNReal.ofReal ?_
  exact W.pinned_mean hp ht (hV.data n)

open Cloud Cut

theorem pinned_cutoff (G : Couple a d μ η m₀) (hx : Pin μ η m₀ ξ) :
    PinnedLaw (biased a d μ η m₀) (Cloud.flow a) (state a d μ) (state a d η) ξ := by
  let _ := G.prob
  exact ⟨(CutPair G).orderQ,fun _ ht => G.backed.positive ht,
    fun _ ht _ hm => (CutPair G).aemeas ht hm,
    fun _ ht _ hm => cutoff_positive_origin G hx ht hm,
    fun _ _ hs hst ht _ hm => cutoff_positive_heat G hs hst ht hm⟩

end StableHeat.Growth

#print axioms StableHeat.Growth.Share.pinned
#print axioms StableHeat.Growth.pinned_cutoff

