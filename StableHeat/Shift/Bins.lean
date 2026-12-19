import StableHeat.Shift.Time

/-! Reading the restarted configuration through the finite bins of the Poisson construction. -/
noncomputable section
namespace StableHeat.Cloud
open Real Set MeasureTheory Filter Topology Function Poisson
open scoped ENNReal
variable {a s t r : ℝ} {A : Set World} {f g : Mark → ℝ} {F G : World → ℝ} {ω : World} {p : Mark}


def binOf (m : Measure Mark) : Bin Mark :=
  ⟨if m univ < ∞ then m else 0, ⟨by split <;> simp_all⟩⟩

lemma mbinOf : Measurable binOf :=
  (Measurable.ite (measurableSet_lt (Measure.measurable_coe MeasurableSet.univ)
    measurable_const) measurable_id' measurable_const).subtype_mk

def bins (a : ℝ) (m : Measure Mark) : World :=
  fun i => binOf (m.restrict (area (intensity a) i))

lemma mbins (a) : Measurable (bins a) := by
  refine Measurable.of_eval fun i => mbinOf.comp ?_
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [Measure.restrict_apply hB]
  exact Measure.measurable_coe (hB.inter (marea _ _))

lemma bin_eq {m : Measure Mark} {i} (h : m (area (intensity a) i) < ∞) :
    (bins a m i : Measure Mark) = m.restrict (area (intensity a) i) :=
  ite_eq_left (by rwa [Measure.restrict_apply_univ])

lemma bins_N {m : Measure Mark} (h : ∀ i, m (area (intensity a) i) < ∞) :
    N (bins a m) = m := by
  simp only [N,bin_eq (h _),area]
  exact sum_restrict_disjointed_spanningSets _ _

lemma proper_bins (a) :
    ∀ᵐ ω ∂base a, ∀ i, (N ω).restrict (area (intensity a) i) = (ω i : Measure Mark) := by
  have hm : ∀ᵐ ω ∂base a, ∀ i, (ω i : Measure Mark) (area (intensity a) i)ᶜ = 0 := by
    refine ae_all_iff.mpr fun i => (lintegral_eq_zero_iff
      ((Measure.measurable_coe (marea (intensity a) i).compl).comp
        (measurable_subtypeVal.comp (measurable_pi_apply i)))).mp ?_
    change (∫⁻ ω, (ω i : Measure Mark) (area (intensity a) i)ᶜ ∂prob (intensity a)) = 0
    rw [Loeb.bin_mean (intensity a) i (marea _ _).compl,part,
      Measure.restrict_apply' (marea _ _),compl_inter_self,measure_empty]
  filter_upwards [hm] with ω hw i
  have he (j) := Measure.restrict_eq_self_of_ae_mem (s := area (intensity a) j)
    (μ := (ω j : Measure Mark)) (ae_iff.mpr (hw j))
  ext B hB
  rw [N,Measure.restrict_sum _ (marea _ _),Measure.sum_apply_of_countable,tsum_eq_single i,he]
  intro j hj
  have hd : Disjoint (area (intensity a) i) (area (intensity a) j) :=
    disjoint_disjointed _ (Ne.symm hj)
  rw [← he j,Measure.restrict_restrict (marea _ _),Set.disjoint_iff_inter_eq_empty.mp hd,
    Measure.restrict_empty]; rfl

def future (a t : ℝ) (ω : World) := bins a (recent t (N ω))

lemma mfuture (a t) : Measurable (future a t) := by
  refine (mbins a).comp ?_
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [recent_apply _ hB]
  exact mN_eval (((rewind_meas _) hB).inter (later_meas _))

lemma recent_finite (a) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂base a, ∀ i, recent t (N ω) (area (intensity a) i) < ∞ := by
  refine ae_all_iff.mpr fun i => ?_
  have hm := marea (intensity a) i
  simp only [recent_apply _ hm]
  apply finite_count (intensity a) (((rewind_meas t) hm).inter (later_meas _))
  rw [← recent_apply _ hm,recent_intensity ht]
  simpa only [part,Measure.restrict_apply_univ] using measure_lt_top (part (intensity a) i) univ

lemma future_N (a) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂base a, N (future a t ω) = recent t (N ω) :=
  (recent_finite a ht).mono fun _ h => bins_N h

end StableHeat.Cloud
