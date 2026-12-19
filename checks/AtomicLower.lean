import checks.AtomPartition

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {ν : Measure Mark} {F : ℝ → ℝ → ℝ} {J : Mark → ℝ}

theorem atomic_lower [SFinite ν] (hs : SimpleMarks ν) (hst : s ≤ t) (hF : Fine s t F)
    (hl : ∀ p : Mark, p.1 ∈ Ioc s t → ν {p} ≠ 0 →
      Tendsto (fun n => termAt F n s t p.1) atTop (𝓝 (J p))) :
    (∫⁻ p in markSpan s t, ENNReal.ofReal (J p) ∂ν) ≤
      liminf (fun n => ENNReal.ofReal (splitSum F n s t)) atTop := by
  let D := {p : Mark | p.1 ∈ Ioc s t ∧ ν {p} ≠ 0}
  have hd : D.Countable := by
    have hc : {p : Mark | 0 < ν {q | id q = p}}.Countable :=
      Measure.countable_meas_level_set_pos measurable_id'
    exact hc.mono fun _ hp => pos_iff_ne_zero.mpr hp.2
  have he : markSpan s t =ᵐ[ν] D := by
    filter_upwards [hs] with p hp
    exact ⟨fun hu => ⟨hu,hp.2.1.trans_ne one_ne_zero⟩,fun hu => hu.1⟩
  rw [Measure.restrict_congr_set he,lintegral_countable _ hd,tsum_eq_iSup_sum]
  apply iSup_le
  intro E
  have hu : Set.InjOn (fun q : D => q.val.1) (↑E : Set D) :=
    fun p _ q _ he => Subtype.ext (distinct_marks hs p.property.2 q.property.2 he)
  have hh := finite_lower hst hF (fun q : D => q.val.1)
    (g := fun q => J q) (fun q _ => q.property.1) hu
    (fun q _ => hl q q.property.1 q.property.2)
  refine (le_of_eq (Finset.sum_congr rfl ?_)).trans hh
  intro q _
  rw [(hs.atom q.property.2).2.1,mul_one]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ}

lemma noise_sfinite (N : Noise a P ℱ) [IsProbabilityMeasure P] :
    ∀ᵐ w ∂P, SFinite (N.N w) := by
  filter_upwards [(Counting.toRain N).reads] with w hw
  change Cloud.N ((Counting.toRain N).config w) = N.N w at hw
  rw [← hw]
  infer_instance

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.atomic_lower
#print axioms StableHeat.Growth.Sampling.Quadratic.noise_sfinite

