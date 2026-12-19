import StableHeat.Cloud.Past
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! A free ultrafilter and the ring of internal events. The base law is fixed across the approximants. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
def U := Ultrafilter.of (atTop : Filter ℕ)
def L : Filter ℕ := U
instance : NeBot L := Ultrafilter.neBot _
lemma finer : L ≤ atTop := Ultrafilter.of_le _

structure Sample (Ω : Type*) where
  get : ℕ → Ω

variable {Ω : Type*} {A B : ℕ → Set Ω}
def ev (A : ℕ → Set Ω) : Set (Sample Ω) := {x | ∀ᶠ n in L, x.get n ∈ A n}

@[simp] lemma ev_empty : ev (fun _ => (∅ : Set Ω)) = ∅ := by
  ext; simp [ev,NeBot.ne (f := L)]
@[simp] lemma ev_all : ev (fun _ => (univ : Set Ω)) = univ := by
  ext; simp [ev]
lemma ev_union (A B : ℕ → Set Ω) : ev (fun n => A n ∪ B n) = ev A ∪ ev B := by
  ext x; exact Ultrafilter.eventually_or
lemma ev_inter (A B : ℕ → Set Ω) : ev (fun n => A n ∩ B n) = ev A ∩ ev B := by
  ext x; exact eventually_and
lemma ev_compl (A : ℕ → Set Ω) : ev (fun n => (A n)ᶜ) = (ev A)ᶜ := by
  ext x; exact Ultrafilter.eventually_not
lemma ev_diff (A B : ℕ → Set Ω) : ev (fun n => A n \ B n) = ev A \ ev B := by
  rw [sdiff_eq,← ev_compl,← ev_inter]; rfl

lemma ev_nonempty [Nonempty Ω] : (ev A).Nonempty ↔ ∀ᶠ n in L, (A n).Nonempty := by
  constructor
  · rintro ⟨x,hx⟩
    exact Eventually.mono hx fun _ he => ⟨_,he⟩
  · intro h
    choose! x hx using fun n (hn : (A n).Nonempty) => hn
    exact ⟨⟨x⟩,h.mono fun n hn => hx n hn⟩

lemma ev_eq_empty [Nonempty Ω] : ev A = ∅ ↔ ∀ᶠ n in L, A n = ∅ := by
  rw [← not_nonempty_iff_eq_empty,ev_nonempty]
  change (¬ ∀ᶠ n in (U : Filter ℕ), (A n).Nonempty) ↔ _
  rw [← Ultrafilter.eventually_not]
  simp only [not_nonempty_iff_eq_empty]; rfl

lemma ev_subset [Nonempty Ω] : ev A ⊆ ev B ↔ ∀ᶠ n in L, A n ⊆ B n := by
  rw [← sdiff_eq_empty,← ev_diff,ev_eq_empty]
  simp only [sdiff_eq_empty]

lemma ev_equal [Nonempty Ω] : ev A = ev B ↔ A =ᶠ[L] B := by
  rw [Set.Subset.antisymm_iff,ev_subset,ev_subset,← eventually_and]
  simp only [← Set.Subset.antisymm_iff]; rfl

lemma ev_disjoint [Nonempty Ω] : Disjoint (ev A) (ev B) ↔ ∀ᶠ n in L, Disjoint (A n) (B n) := by
  rw [disjoint_iff_inter_eq_empty,← ev_inter,ev_eq_empty]
  simp only [disjoint_iff_inter_eq_empty]

variable (m : MeasurableSpace Ω)
def ringSets : Set (Set (Sample Ω)) := {D | ∃ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) ∧ ev A = D}
@[instance_reducible] def sigma := MeasurableSpace.generateFrom (ringSets m)

instance space [m : MeasurableSpace Ω] : MeasurableSpace (Sample Ω) := sigma m

lemma ring_sets : IsSetRing (ringSets m) where
  empty_mem := ⟨_,fun _ => MeasurableSet.empty,ev_empty⟩
  union_mem := by
    rintro _ _ ⟨A,h,rfl⟩ ⟨B,k,rfl⟩
    exact ⟨_,fun n => (h n).union (k n),ev_union _ _⟩
  sdiff_mem := by
    rintro _ _ ⟨A,h,rfl⟩ ⟨B,k,rfl⟩
    exact ⟨_,fun n => (h n).diff (k n),ev_diff _ _⟩

lemma all_mem : univ ∈ ringSets m := ⟨_,fun _ => MeasurableSet.univ,ev_all⟩

variable {m}
lemma mev (h : ∀ n, MeasurableSet[m] (A n)) : MeasurableSet[sigma m] (ev A) :=
  MeasurableSpace.measurableSet_generateFrom ⟨A,h,rfl⟩

lemma sigma_mono {m' : MeasurableSpace Ω} (h : m ≤ m') : sigma m ≤ sigma m' := by
  refine MeasurableSpace.generateFrom_mono ?_
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨A,fun n => h _ (hA n),rfl⟩

end StableHeat.Loeb
