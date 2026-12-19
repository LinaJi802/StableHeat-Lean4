import StableHeat.Cloud.Past

/-! Almost-sure statements at points, and simplicity of the time
projection. No enumeration or ordering of the full infinite measure. -/
noncomputable section
namespace StableHeat.Cloud
open Set MeasureTheory Filter Topology
open scoped ENNReal
variable {E : Type*} [MeasurableSpace E] {m : Measure E} [SigmaFinite m]

lemma ae_points {F : Config E → E → Prop}
    (hm : MeasurableSet {p : Config E × E | ¬F p.1 p.2})
    (h : ∀ᵐ x ∂m, ∀ᵐ ω ∂prob m, F (add m ω x) x) :
    ∀ᵐ ω ∂prob m, ∀ᵐ x ∂N ω, F ω x := by
  classical
  let g := fun ω x => if F ω x then (0:ℝ≥0∞) else 1
  have hg : Measurable (Function.uncurry g) :=
    Measurable.ite (by
      convert hm.compl using 1
      ext p; simp : MeasurableSet {p : Config E × E | F p.1 p.2})
      measurable_const measurable_const
  have he := campbell m hg
  have hu : (∫⁻ ω, ∫⁻ x, g ω x ∂N ω ∂prob m) = 0 := by
    rw [he]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [h] with x hx
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hx] with ω hw
    simp [g,hw]
  filter_upwards [(lintegral_eq_zero_iff (mN measurable_id' hg)).mp hu] with ω hω
  have hi : Measurable (g ω) := hg.comp (measurable_const.prodMk measurable_id')
  filter_upwards [(lintegral_eq_zero_iff hi).mp hω] with x hx
  simpa [g] using hx

def level (t : ℝ) := {p : Mark | p.1=t}
lemma mlevel (t) : MeasurableSet (level t) :=
  measurable_fst (measurableSet_singleton _)

lemma mlevel_count {S : Type*} [MeasurableSpace S] {ω : S → World} {t : S → ℝ}
    (ho : Measurable ω) (ht : Measurable t) :
    Measurable (fun s => N (ω s) (level (t s))) := by
  simp_rw [← lintegral_indicator_one (mlevel (t _))]
  refine mN ho (F := fun s => (level (t s)).indicator 1) ?_
  have hh : MeasurableSet {p : S × Mark | p.2.1 = t p.1} :=
    measurableSet_eq_fun measurable_snd.fst (ht.comp measurable_fst)
  exact measurable_const.indicator hh

lemma level_zero (a t) : intensity a (level t) = 0 := by
  have e : level t = ({t} : Set ℝ) ×ˢ (univ : Set (ℝ × ℝ)) := by ext p; simp [level]
  rw [e,intensity,Measure.prod_prod,show (volume.restrict (Ioi (0:ℝ))) {t} = 0 by
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton t)),zero_mul]

lemma absence {B : Set E} (hB : MeasurableSet B) (hf : m B = 0) :
    ∀ᵐ ω ∂prob m, N ω B = 0 :=
  (lintegral_eq_zero_iff (mN_eval hB)).mp ((mean_count m hB).trans hf)

lemma simple (a : ℝ) : ∀ᵐ ω ∂base a, ∀ᵐ p ∂N ω, N ω {p} = 1 ∧ N ω (level p.1) = 1 := by
  apply ae_points (m := intensity a)
  · have h₁ : Measurable (fun p : World × Mark => N p.1 {p.2}) := by
      simp_rw [← lintegral_indicator_one (measurableSet_singleton _)]
      exact mN measurable_fst (F := fun p : World × Mark => ({p.2} : Set Mark).indicator 1)
        (measurable_const.indicator (measurableSet_eq_fun measurable_snd measurable_fst.snd))
    exact ((h₁ (measurableSet_singleton 1)).inter
      (mlevel_count measurable_fst measurable_snd.fst (measurableSet_singleton 1))).compl
  filter_upwards with p
  filter_upwards [absence (mlevel _) (level_zero a p.1)] with ω hw
  have hs : N ω {p} = 0 := measure_mono_null (singleton_subset_iff.mpr rfl) hw
  rw [count_add _ _ (mem_singleton p),hs,zero_add,count_add _ _ (show p ∈ level p.1 from rfl),
    hw,zero_add]
  exact ⟨rfl,rfl⟩

end StableHeat.Cloud
