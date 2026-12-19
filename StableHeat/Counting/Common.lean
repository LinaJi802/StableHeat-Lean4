import StableHeat.Counting.Determine

/-! Equivalence of a common law of the full random measure with marginal Poisson counts and independence on disjoint families. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}

abbrev Ordinary (a : ℝ) (P : Measure Ω) (X : Ω → Measure Mark) : Prop :=
  (∀ B : Set Mark, MeasurableSet B → intensity a B < ∞ →
    P.map (fun ω => X ω B) = poisson (intensity a B)) ∧
  ∀ {ι : Type} [Fintype ι] (C : ι → Set Mark), (∀ i, MeasurableSet (C i)) →
    (∀ i, intensity a (C i) < ∞) → Pairwise (Disjoint on C) →
    iIndepFun (fun i ω => X ω (C i)) P

variable [IsProbabilityMeasure P] {X : Ω → Measure Mark}

lemma ordinary_joint (hm : Measurable X) (ho : Ordinary a P X) [Fintype ι]
    {C : ι → Set Mark} (hc : ∀ i, MeasurableSet (C i))
    (hf : ∀ i, intensity a (C i) < ∞) (hd : Pairwise (Disjoint on C)) :
    P.map (fun ω i => X ω (C i)) = Measure.pi (fun i => poisson (intensity a (C i))) := by
  have he := (iIndepFun_iff_map_fun_eq_pi_map (fun i =>
    ((Measure.measurable_coe (hc i)).comp hm).aemeasurable)).mp (ho.2 _ hc hf hd)
  exact he.trans (congrArg Measure.pi (funext fun i => ho.1 _ (hc i) (hf i)))

lemma ordinary_shared (hm : Measurable X) (ho : Ordinary a P X) :
    P.map X = shared a := by
  refine determine (a := a) ?_
  rintro _ ⟨ι,hι,C,r,hc,hd,rfl⟩
  let V := fun ν : Measure Mark => fun i => ν (C i)
  have hv : Measurable V := .of_eval fun i => Measure.measurable_coe (hc i).meas
  have he : (P.map X).map V = (shared a).map V := by
    rw [shared,Measure.map_map hv hm,Measure.map_map hv cloud_meas]
    exact (ordinary_joint hm ho (fun i => (hc i).meas) (fun i => (hc i).finite) hd).trans
      (joint C (fun i => (hc i).meas) (fun i => (hc i).finite) hd).symm
  have he' := congrArg (fun σ : Measure (ι → ℝ≥0∞) => ∫ v, vector r v ∂σ) he
  simpa only [integral_map hv.aemeasurable (vector_meas r).aestronglyMeasurable] using! he'

lemma shared_ordinary (hm : Measurable X) (he : P.map X = shared a) :
    Ordinary a P X := by
  have marginal' (B) (hB : MeasurableSet B) (hf : intensity a B < ∞) :
      P.map (fun ω => X ω B) = poisson (intensity a B) := by
    change P.map ((fun ν : Measure Mark => ν B) ∘ X) = _
    rw [← Measure.map_map (Measure.measurable_coe hB) hm,he,shared,
      Measure.map_map (Measure.measurable_coe hB) cloud_meas]
    exact marginal hB hf
  refine ⟨marginal',?_⟩
  intro ι hι C hc hf hd
  rw [iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => X ω (C i)) (fun i =>
      ((Measure.measurable_coe (hc i)).comp hm).aemeasurable)]
  let V := fun ν : Measure Mark => fun i => ν (C i)
  have hv : Measurable V := .of_eval fun i => Measure.measurable_coe (hc i)
  change P.map (V ∘ X) = _
  rw [← Measure.map_map hv hm,he,shared,Measure.map_map hv cloud_meas]
  exact (joint C hc hf hd).trans (congrArg Measure.pi
    (funext fun i => (marginal' _ (hc i) (hf i)).symm))

theorem ordinary_iff_shared (hm : Measurable X) : Ordinary a P X ↔ P.map X = shared a :=
  ⟨ordinary_shared hm,shared_ordinary hm⟩

lemma Rain.shared_law (R : Rain a P ℱ) : P.map R.N = shared a :=
  ordinary_shared R.measurable ⟨R.counts,R.disjoint⟩

end StableHeat.Counting

