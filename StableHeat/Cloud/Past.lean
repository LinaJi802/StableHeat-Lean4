import StableHeat.Cloud.Noise

/-! The canonical past consists of measurable events unchanged by
adding any one point at a later time. It is right-continuous, and the
conditional Poisson law holds for the whole past. -/
noncomputable section
namespace StableHeat.Cloud
open Set MeasureTheory ProbabilityTheory Filter Topology Real Poisson MeasurableSpace
open scoped ENNReal
abbrev World := Config Mark

def Locked (a t : ℝ) (A : Set World) : Prop :=
  ∀ ω p, t < p.1 → (mark a ω p ∈ A ↔ ω ∈ A)

@[instance_reducible] def past (a t : ℝ) : MeasurableSpace World where
  MeasurableSet' A := MeasurableSet A ∧ Locked a t A
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ _ _ => Iff.rfl⟩
  measurableSet_compl := fun _ h => ⟨h.1.compl,fun ω p hp => (h.2 ω p hp).not⟩
  measurableSet_iUnion := by
    intro A h
    refine ⟨MeasurableSet.iUnion fun i => (h i).1,fun ω p hp => ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun i => (h i).2 ω p hp

def flow (a : ℝ) : Filtration ℝ (inferInstance : MeasurableSpace World) where
  seq := past a
  mono' := fun _ _ h _ hA => ⟨hA.1,fun ω p hp => hA.2 ω p (h.trans_lt hp)⟩
  le' := fun _ _ h => h.1

instance flow_right (a) : (flow a).IsRightContinuous := by
  constructor
  intro t A hA
  rw [Filtration.rightCont_eq] at hA
  have h (r) (hr : t < r) : MeasurableSet A ∧ Locked a r A :=
    measurableSet_iInf.mp (measurableSet_iInf.mp hA r) hr
  refine ⟨(h (t+1) (by linarith)).1,fun ω p hp => ?_⟩
  obtain ⟨r,hr,hp'⟩ := exists_between hp
  exact (h r hr).2 ω p hp'

variable {a s t : ℝ} {A : Set World} {f : Mark → ℝ}

lemma locked_past (h : MeasurableSet[flow a s] A) (hf : Slab a s t f) :
    Fixed (intensity a) (Function.support f) A := by
  exact ae_of_all _ fun ω p hp => h.2 ω p (by
    by_contra hn
    exact hp (hf.time p (fun hu => hn hu.1)))

lemma raw_eq (ω : World) (a : ℝ) (p : Mark) (hf : f p = 0) :
    raw N f (mark a ω p) = raw N f ω := by
  rw [raw,raw,mark,add_N]
  by_cases hi : Integrable f (N ω)
  · rw [integral_add_measure hi (integrable_dirac (by finiteness)),integral_dirac,hf,add_zero]
  · rw [integral_undef hi,integral_undef (fun hu => hi (hu.mono_measure
      (Measure.le_add_right le_rfl)))]

lemma past_map {S : Type*} [MeasurableSpace S] {X : World → S} (h : Measurable X)
    (he : ∀ ω p, t < p.1 → X (mark a ω p) = X ω) :
    Measurable[flow a t] X := by
  intro A hA
  refine ⟨h hA,fun ω p hp => ?_⟩
  exact iff_of_eq (congrArg (· ∈ A) (he ω p hp))

lemma raw_adapted (hf : Slab a s t f) : Measurable[flow a t] (raw N f) :=
  past_map (mraw hf.meas) fun ω p hp => raw_eq ω _ p (hf.time p (fun h => hp.not_ge h.2))

lemma support (a : ℝ) :
    ∀ᵐ ω ∂base a, ∀ᵐ p ∂N ω, 0 < p.1 ∧ 0 < p.2.2 := by
  let B := {p : Mark | ¬(0 < p.1 ∧ 0 < p.2.2)}
  have hB : MeasurableSet B := by
    apply MeasurableSet.compl (s := {p : Mark | 0 < p.1 ∧ 0 < p.2.2})
    exact (measurableSet_lt (measurable_const (a := (0:ℝ))) (measurable_fst (β := ℝ × ℝ))).inter
      (measurableSet_lt (measurable_const (a := (0:ℝ))) (show Measurable (fun p : Mark => p.2.2) from measurable_snd.snd))
  have hh : intensity a B = 0 := by
    apply ae_iff.mp
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        (Levy.ae_pos a))] with p hp hy
    exact ⟨hp,hy⟩
  have he := (lintegral_eq_zero_iff (mN_eval hB)).mp ((mean_count (intensity a) hB).trans hh)
  exact he.mono fun ω hw => ae_iff.mpr hw

def canonical (a : ℝ) : Raw a (base a) (flow a) where
  N := N
  support := support a
  adapted := fun _ _ h => raw_adapted h
  finite := fun _ _ h => (raw_int _ h.meas h.integrable).1
  mean := fun _ _ h _ hA => mean_slab h hA.1 (locked_past hA h)
  law := fun _ _ h _ hA => law_slab h hA.1 (locked_past hA h)

/-- A Poisson random measure of the required intensity on a probability
space satisfying the usual conditions. -/
def noise (a : ℝ) : Noise a (base a).completion (augment (base a) (flow a)) :=
  (canonical a).noise

end StableHeat.Cloud
