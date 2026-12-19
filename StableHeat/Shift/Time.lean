import StableHeat.Shift.Transform

/-! The stable branching intensity is preserved by restarting the clock. -/
noncomputable section
namespace StableHeat.Cloud
open Real Set MeasureTheory Filter Topology Function Poisson
open scoped ENNReal
variable {a s t r : ℝ} {A : Set World} {f g : Mark → ℝ} {F G : World → ℝ} {ω : World} {p : Mark}


def later (t : ℝ) : Set Mark := Ioi t ×ˢ univ
def rewind (t : ℝ) (p : Mark) : Mark := (p.1-t,p.2)
def advance (t : ℝ) (p : Mark) : Mark := (t+p.1,p.2)
lemma later_meas (t) : MeasurableSet (later t) := measurableSet_Ioi.prod MeasurableSet.univ
@[simp] lemma later_iff (t p) : p ∈ later t ↔ t < p.1 := by simp [later]
@[simp] lemma advance_rewind (t p) : advance t (rewind t p) = p := by simp [rewind,advance]
@[simp] lemma rewind_advance (t p) : rewind t (advance t p) = p := by simp [rewind,advance]

lemma rewind_meas (t) : Measurable (rewind t) :=
  (measurable_fst.sub measurable_const).prodMk measurable_snd
lemma advance_meas (t) : Measurable (advance t) :=
  (measurable_const.add measurable_fst).prodMk measurable_snd

lemma time_reset (ht : 0 ≤ t) (a) :
    MeasurePreserving (rewind t) ((intensity a).restrict (later t)) (intensity a) := by
  have hm := (measurePreserving_sub_right (volume : Measure ℝ) t).restrict_preimage
    (measurableSet_Ioi (a := (0:ℝ)))
  rw [show (fun x => x-t) ⁻¹' Ioi 0 = Ioi t by ext; simp] at hm
  unfold later intensity
  rw [← Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi ht)]
  exact hm.prod (MeasurePreserving.id _)

def recent (t : ℝ) (m : Measure Mark) := (m.restrict (later t)).map (rewind t)

lemma recent_apply (m : Measure Mark) {B : Set Mark} (hB : MeasurableSet B) (t) :
    recent t m B = m ((rewind t ⁻¹' B) ∩ later t) := by
  rw [recent,Measure.map_apply (rewind_meas _) hB,Measure.restrict_apply' (later_meas _)]

lemma recent_intensity (ht : 0 ≤ t) (a) : recent t (intensity a) = intensity a :=
  (time_reset ht a).map_eq

lemma recent_add (m : Measure Mark) (t p) :
    recent t (m + Measure.dirac p) =
      if t < p.1 then recent t m + Measure.dirac (rewind t p) else recent t m := by
  ext A hA
  rw [recent_apply _ hA,add_apply,
    Measure.dirac_apply' _ (((rewind_meas t) hA).inter (later_meas t))]
  split <;> rename_i h
  · rw [add_apply,Measure.dirac_apply' _ hA,recent_apply _ hA]
    by_cases hA' : rewind t p ∈ A <;> simp [h,hA']
  · rw [recent_apply _ hA]
    simp [h]

def delay (t : ℝ) (f : Mark → ℝ) := (later t).indicator (f ∘ rewind t)
lemma mdelay (hf : Measurable f) (t) : Measurable (delay t f) :=
  (hf.comp (rewind_meas t)).indicator (later_meas t)

lemma delay_support (t f) :
    Function.support (delay t f) = rewind t ⁻¹' Function.support f ∩ later t := by
  ext p; by_cases h : t < p.1 <;> simp [delay,h]

lemma delay_int (m : Measure Mark) (hf : Measurable f) (t) :
    (∫ p, delay t f p ∂m) = ∫ p, f p ∂recent t m := by
  rw [delay,integral_indicator (later_meas t),recent,
    integral_map (rewind_meas t).aemeasurable hf.aestronglyMeasurable]
  rfl

lemma Probe.delay (h : Probe a f) (ht : 0 ≤ t) : Probe a (Cloud.delay t f) := by
  obtain ⟨C,hC⟩ := h.size
  refine ⟨mdelay h.meas _,⟨C,fun p => ?_⟩,?_⟩
  · by_cases hp : p ∈ later t
    · rw [Cloud.delay,indicator_of_mem hp]; exact hC _
    rw [Cloud.delay,indicator_of_notMem hp,abs_zero]
    exact (abs_nonneg _).trans (hC p)
  · have hm : MeasurableSet (Function.support f) := h.meas (measurableSet_singleton _).compl
    rw [delay_support,← recent_apply _ hm,recent_intensity ht]
    exact h.finite

lemma after_law (h : Probe a f) (ht : 0 ≤ t) (hA : MeasurableSet[flow a t] A) :
    (∫ ω in A, exp (-raw N (delay t f) ω) ∂base a) =
      (base a).real A * ∫ ω, exp (-raw N f ω) ∂base a := by
  have hh := h.law MeasurableSet.univ (ae_of_all _ fun _ _ _ => Iff.rfl)
  rw [Measure.restrict_univ,probReal_univ,one_mul] at hh
  have he : Fixed (intensity a) (Function.support (delay t f)) A := by
    rw [delay_support]
    exact ae_of_all _ fun ω p hp => hA.2 ω p ((later_iff t p).mp hp.2)
  rw [hh,(h.delay ht).law hA.1 he]
  have hi : (fun p => exp (-delay t f p)-1) = delay t (fun p => exp (-f p)-1) := by
    funext p
    by_cases hp : p ∈ later t
    · rw [Cloud.delay,Cloud.delay,Set.indicator_of_mem hp,Set.indicator_of_mem hp]; rfl
    rw [Cloud.delay,Cloud.delay,Set.indicator_of_notMem hp,Set.indicator_of_notMem hp]; simp
  rw [hi,delay_int (f := fun p => exp (-f p)-1) _ (h.meas.neg.exp.sub measurable_const),recent_intensity ht]

end StableHeat.Cloud
