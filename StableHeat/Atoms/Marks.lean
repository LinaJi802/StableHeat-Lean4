import StableHeat.Atoms.Front
import StableHeat.Compensation.Full
import StableHeat.Recode.Bins

/-! Predictable null sets contain no Poisson marks. In particular the
integrand approximation converges at every atom on a single event. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t r c v T L : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y Z V W : Ω → ℝ} {b : Prop} {A : Set Ω}
variable {D : Set ℝ} {p : Mark} {ν : Measure Mark} {f : Mark → ℝ}

theorem Noise.avoids (N : Noise a P ℱ) {S : Set (Ω × Mark)}
    (hm : MeasurableSet[predict ℱ] S) (hz : P.prod (intensity a) S = 0) :
    ∀ᵐ w ∂P, (N.N w) (Prod.mk w ⁻¹' S) = 0 := by
  let H := S.indicator (1 : Ω × Mark → ℝ≥0∞)
  have hh : Measurable[predict ℱ] H := measurable_const.indicator hm
  obtain ⟨hi,he⟩ := N.compensation hh
  have hm' := predict_le ℱ S hm
  rw [show (∫⁻ q, H q ∂P.prod (intensity a)) = 0 from
    (lintegral_indicator_one hm').trans hz] at he
  filter_upwards [(lintegral_eq_zero_iff' hi).mp he] with w hw
  rw [← lintegral_indicator_one (measurable_prodMk_left hm')]
  exact hw

lemma Approx.at_atoms (h : Approx N b 0 T F X) (hf : Known ℱ F) :
    ∀ᵐ w ∂P, ∀ p, N.N w {p} ≠ 0 →
      Tendsto (fun n => h.H n w p) atTop (𝓝 (F w p)) := by
  let S := {q : Ω × Mark | Tendsto (fun n => h.H n q.1 q.2) atTop (𝓝 (F q.1 q.2))}
  have hm : MeasurableSet[predict ℱ] S := by
    let _ := predict ℱ
    exact measurableSet_tendsto_fun (f := fun n => uncurry (h.H n))
      (fun n => (h.simple n).plan.known) (g := uncurry F) hf
  filter_upwards [N.avoids hm.compl (ae_iff.mp h.fieldLimit)] with w hw p hp
  by_contra he
  exact hp (measure_mono_null (singleton_subset_iff.mpr he) hw)

def SimpleMarks (ν : Measure Mark) : Prop :=
  ∀ᵐ p ∂ν, (0 < p.1 ∧ 0 < p.2.2) ∧ ν {p} = 1 ∧ ν (Cloud.level p.1) = 1

theorem Noise.simple_marks (N : Noise a P ℱ) :
    ∀ᵐ w ∂P, SimpleMarks (N.N w) := by
  let R := Counting.toRain N
  filter_upwards [R.reads,R.config_law.quasiMeasurePreserving.ae (Cloud.simple a),
    N.support] with w hw he hs
  change Cloud.N (R.config w) = N.N w at hw
  rw [hw] at he
  exact hs.and he

lemma SimpleMarks.atom (h : SimpleMarks ν) (hp : ν {p} ≠ 0) :
    (0 < p.1 ∧ 0 < p.2.2) ∧ ν {p} = 1 ∧ ν (Cloud.level p.1) = 1 := by
  by_contra hn
  exact hp (measure_mono_null (singleton_subset_iff.mpr hn) (ae_iff.mp h))

lemma SimpleMarks.empty (h : SimpleMarks ν)
    (ht : ∀ p : Mark, p.1 = t → ν {p} = 0) :
    ν (Cloud.level t) = 0 := by
  apply measure_mono_null _ (ae_iff.mp h)
  intro p hp he
  exact one_ne_zero (he.2.1.symm.trans (ht p hp))

end StableHeat.Poisson
