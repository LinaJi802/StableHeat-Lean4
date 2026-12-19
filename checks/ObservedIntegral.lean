import checks.WindowVersion

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Joint time integration with a sample-dependent upper endpoint. -/

lemma measurable_acc {I : Type*} [MeasurableSpace I] {F : I → ℝ → ℝ} {T : I → ℝ}
    (hf : Measurable (Function.uncurry F)) (ht : Measurable T) (l) :
    Measurable (fun b => acc l (T b) (F b)) := by
  let S := {q : I × ℝ | q.2 ∈ Ioc (l/2) (T q.1)}
  have hs : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (ht.comp measurable_fst))
  suffices he : (fun b => acc l (T b) (F b)) =
      (fun b => ∫ t, S.indicator (Function.uncurry F) (b,t)) by
    rw [he]
    exact ((hf.indicator hs).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  funext b
  rw [acc,← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  by_cases he : t ∈ Ioc (l/2) (T b)
  · rw [indicator_of_mem (show (b,t) ∈ S from he),indicator_of_mem he]; rfl
  rw [indicator_of_notMem (show (b,t) ∉ S from he),indicator_of_notMem he]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}
variable {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "Mₜ" => capital X Y
local notation "Q₀" => shifted P X Y z
local notation "G₀" => Laplace.jointLaw P X Y μ η a z h
local notation "S₁" => record X Y u u' a z h Z
local notation "F₁" => stoppedDensity X Y u u' a z h Z
local notation "H₁" => changedLaw P X Y u u' μ η a z h Z

variable {X' Y' : Path Ω}

omit m in
lemma agrees.work (hw : Wide a h) {b : (ℝ × ℝ) × Ω} (hb : b.1 ∈ Laplace.rect)
    (ha : agrees X Y X' Y' b.2) (ht : t ∈ Icc 0 (spanTime h b.1.1)) (d C u u') :
    workRate X' Y' u u' a h d C b t = workRate X Y u u' a h d C b t := by
  obtain ⟨hy,hL,hj⟩ := ha.at_time hw hb ht d C u u'
  rw [workRate,occupation,workRate,occupation,hy,hL,hj]

omit [IsProbabilityMeasure P] in
lemma cost_meas (H : Twin N μ η X Y u u') (hw : Wide a h) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (ht : AEMeasurable (finish X Y u u' a z h Z) H₁)
    (hs : ∀ᵐ b ∂H₁, b.1 ∈ Laplace.rect ∧ finish X Y u u' a z h Z b ≤ spanTime h b.1.1) :
    AEMeasurable (costTime X Y u u' a z h d C Z) H₁ := by
  obtain ⟨X',Y',hr,he⟩ := window_versions H hd hc h
  have hu : ∀ᵐ b ∂H₁, agrees X Y X' Y' b.2 :=
    (changed_ac _ _ _ _ _ _ _ _ _ _ _).ae_le (Measure.quasiMeasurePreserving_snd.ae he)
  refine (measurable_acc hr.work ht.measurable_mk (ell h)).aemeasurable.congr ?_
  filter_upwards [hu,hs,ht.ae_eq_mk] with b hb hs' he'
  rw [costTime,← he',acc,acc]
  refine setIntegral_congr_fun measurableSet_Ioc (fun t hv => ?_)
  exact hb.work hw hs'.1 ⟨by linarith [hv.1,hw.lower],hv.2.trans hs'.2⟩ d C u u'

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.measurable_acc
#print axioms StableHeat.Growth.Sampling.agrees.work
#print axioms StableHeat.Growth.Sampling.cost_meas

