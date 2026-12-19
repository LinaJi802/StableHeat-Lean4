import StableHeat.Approx.Algebra
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! A ring of events that can be tested by finite elementary schedules on each bounded mark region. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r : ℝ} {F G : Field Ω} {b : Prop} {N : Noise a P ℱ}

structure Box (a s t : ℝ) (D : Set Mark) : Prop where
  measurable : MeasurableSet D
  finite : intensity a D < ∞
  time : ∀ p ∈ D, p.1 ∈ Ioc s t

def mask (D : Set Mark) (A : Set (Ω × Mark)) : Field Ω :=
  fun ω p => (A ∩ Prod.snd ⁻¹' D).indicator (fun _ => (1:ℝ)) (ω,p)
def gates (ℱ : Filtration ℝ m) : Set (Set (Ω × Mark)) :=
  {A | MeasurableSet A ∧ ∀ a s t, 0 ≤ s → s ≤ t →
    ∀ D, Box a s t D → Plan a ℱ t s (mask D A)}

@[instance_reducible] def predict (ℱ : Filtration ℝ m) := MeasurableSpace.generateFrom (gates ℱ)
def Known (ℱ : Filtration ℝ m) (F : Field Ω) :=
  Measurable[predict ℱ] (Function.uncurry F)

variable {D : Set Mark} {A B : Set (Ω × Mark)}

lemma Box.subset (h : Box a s t D) {E} (he : E ⊆ D) (hm : MeasurableSet E) :
    Box a s t E := ⟨hm,(measure_mono he).trans_lt h.finite,fun _ hp => h.time _ (he hp)⟩
lemma Box.slab (h : Box a s t D) :
    Slab a s t (D.indicator fun _ => 1) :=
  ⟨measurable_const.indicator h.measurable,⟨1,fun p => by by_cases h : p ∈ D <;> simp [h]⟩,
    fun p hp => indicator_of_notMem (fun he => hp (h.time _ he)) _,
    (measure_mono Set.support_indicator_subset).trans_lt h.finite⟩

lemma gate_ring (ℱ : Filtration ℝ m) : IsSetRing (gates ℱ) where
  empty_mem := by
    refine ⟨MeasurableSet.empty,fun a s t _ _ D _ => ?_⟩
    have he : mask (Ω := Ω) D ∅ = fun _ _ => 0 := by ext; simp [mask]
    rw [he]; exact .zero _
  union_mem := by
    classical
    intro A B h k
    refine ⟨h.1.union k.1,fun a s t hs ht D hd => ?_⟩
    have hi := (h.2 a s t hs ht D hd).add (k.2 a s t hs ht D hd)
    convert hi.comp (g := fun x => min 1 x) (by fun_prop) (by norm_num) using 1
    ext ω p
    by_cases ha : (ω,p) ∈ A <;> by_cases hb : (ω,p) ∈ B <;> by_cases hp : p ∈ D <;>
      simp [mask,ha,hb,hp]
  sdiff_mem := by
    classical
    intro A B h k
    refine ⟨h.1.diff k.1,fun a s t hs ht D hd => ?_⟩
    have hi := (h.2 a s t hs ht D hd).sub (k.2 a s t hs ht D hd)
    convert hi.comp (g := fun x => max x 0) (by fun_prop) (by norm_num) using 1
    ext ω p
    by_cases ha : (ω,p) ∈ A <;> by_cases hb : (ω,p) ∈ B <;> by_cases hp : p ∈ D <;>
      simp [mask,ha,hb,hp]

lemma mark_gate (ℱ : Filtration ℝ m) (hm : MeasurableSet D) : Prod.snd ⁻¹' D ∈ gates ℱ := by
  refine ⟨measurable_snd hm,fun a s t hs ht E he => ?_⟩
  have hu := he.subset (inter_subset_right (s := D)) (hm.inter he.measurable)
  convert Plan.slab (ℱ := ℱ) hs ht hu.slab using 1
  classical
  ext; simp [mask,indicator_apply]

lemma time_gate {U : Set Ω} (h : MeasurableSet[ℱ r] U) :
    {q : Ω × Mark | r < q.2.1 ∧ q.1 ∈ U} ∈ gates ℱ := by
  classical
  refine ⟨(measurable_snd.fst measurableSet_Ioi).inter (measurable_fst (ℱ.le _ _ h)),
    fun a s t hs ht E he => ?_⟩
  by_cases hr : r ≤ t
  · let D := E ∩ {p : Mark | r < p.1}
    have hd : Box a (max s r) t D := by
      refine ⟨he.measurable.inter (measurable_fst measurableSet_Ioi),
        (measure_mono inter_subset_left).trans_lt he.finite,fun p hp => ?_⟩
      exact ⟨max_lt (he.time p hp.1).1 hp.2,(he.time p hp.1).2⟩
    have hm := ℱ.mono (le_max_right s r) U h
    have hp := Plan.slab (ℱ := ℱ) (hs.trans (le_max_left _ _)) (max_le ht hr) hd.slab
    convert (Plan.branch U hm hp (.zero _)).extend hs (le_max_left _ _) (max_le ht hr) using 1
    ext ω p
    by_cases hu : ω ∈ U <;> simp [mask,indicator_apply,D,hu,and_comm]
  · convert (Plan.zero (a := a) (ℱ := ℱ) (t := t) s) using 1
    ext ω p
    apply indicator_of_notMem
    intro hp
    exact hr (hp.1.1.le.trans (he.time p hp.2).2)

end StableHeat.Poisson
