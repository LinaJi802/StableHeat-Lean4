import StableHeat.Counting.Partition

/-! A determining class on the space of measures, built only from finite families of disjoint cells and bounded Laplace observations. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}

open Laws

def tests (a : ℝ) : Set (Measure Mark → ℝ) :=
  {F | ∃ (ι : Type) (hι : Fintype ι) (C : ι → Set Mark) (r : ι → ℕ),
    (∀ i, Patch a (C i)) ∧ Pairwise (Disjoint on C) ∧ F = @product ι hι C r}

lemma vector_meas [Fintype ι] (r : ι → ℕ) : Measurable (vector r) :=
  Finset.measurable_fun_prod _ fun i _ => (decay_meas.comp (measurable_pi_apply i)).pow_const _

lemma product_meas [Fintype ι] {C : ι → Set Mark} (h : ∀ i, Patch a (C i)) (r) :
    Measurable (product C r) :=
  (vector_meas r).comp (Measurable.of_eval fun i => Measure.measurable_coe (h i).meas)

lemma tests_obs (a) : ∀ F ∈ tests a, Observable F := by
  rintro _ ⟨ι,hι,C,r,hc,_,rfl⟩
  refine ⟨product_meas hc r,fun ν => ?_⟩
  have hn (i) (_ : i ∈ Finset.univ) := pow_nonneg (decay_mem (ν (C i))).1 (r i)
  exact ⟨Finset.prod_nonneg hn,Finset.prod_le_one₀ hn fun _ _ =>
    pow_le_one₀ (decay_mem _).1 (decay_mem _).2⟩

lemma one_test (a) : (fun _ => (1:ℝ)) ∈ tests a := by
  refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,
    fun i => i.elim,funext fun ν => ?_⟩
  simp [product,vector]

lemma coordinate (h : Patch a B) :
    Multiplier (tests a) (fun ν => decay (ν B)) := by
  refine ⟨⟨decay_meas.comp (Measure.measurable_coe h.meas),fun _ => decay_mem _⟩,?_⟩
  rintro _ ⟨ι,hι,C,r,hc,hd,rfl⟩
  exact ⟨Option (ι ⊕ ι),inferInstance,divide C B,powers r,divide_patch hc h,
    divide_disjoint hd B,funext (divide_product hc hd h r)⟩

lemma determine {μ ν : Measure (Measure Mark)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : Agree (tests a) μ ν) : μ = ν := by
  let m₀ := (inferInstance : MeasurableSpace (Measure Mark))
  refine he.ext (one_test a) (tests_obs a) fun M h => ?_
  have hid : Measurable[M,m₀] (id : Measure Mark → Measure Mark) := by
    refine @measurable_law _ M a id fun B hb => ?_
    have hm := recover_meas.comp (h _ (coordinate hb))
    simpa only [comp_def,recover_decay,id_eq] using hm
  exact fun _ hs => hid hs

end StableHeat.Counting

