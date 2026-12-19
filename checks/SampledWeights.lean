import checks.EdgeLaws

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

lemma roll_add (Q : Measure Ω) [SFinite Q] (a) (hs : s ≤ r) (ht : r ≤ t) :
    roll Q a s t = roll Q a s r + roll Q a r t := by
  rw [roll_restrict Q a s r le_rfl ht,roll_restrict Q a r t hs le_rfl]
  have hu : {q : Ω × Mark | q.2.1 ∈ Ioc s r} ∪ {q | q.2.1 ∈ Ioc r t} =
      {q | q.2.1 ∈ Ioc s t} := by
    exact congrArg (fun U : Set ℝ => (fun q : Ω × Mark => q.2.1) ⁻¹' U)
      (Ioc_union_Ioc_eq_Ioc hs ht)
  have hd : Disjoint {q : Ω × Mark | q.2.1 ∈ Ioc s r} {q | q.2.1 ∈ Ioc r t} :=
    disjoint_left.mpr fun _ h h' => h'.1.not_ge h.2
  rw [← Measure.restrict_union hd (measurable_snd.fst measurableSet_Ioc),hu]
  exact (Measure.restrict_eq_self_of_ae_mem (roll_time Q a s t)).symm

def gridWeight (L : Track Ω) (n : ℕ) (s t : ℝ) (q : Ω × Mark) :=
  L (cell n s t q.2.1).1 q.1

lemma grid_meas (hl : Trace Q ℱ T L L₀) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (n : ℕ) : Measurable (gridWeight L n s t) := by
  induction n generalizing s t with
  | zero => exact (hl.weight ⟨hs,hst.trans ht⟩).meas.comp measurable_fst
  | succ n ih =>
    have h₁ : s ≤ (s+t)/2 := by linarith
    have h₂ : (s+t)/2 ≤ t := by linarith
    have hm : MeasurableSet {q : Ω × Mark | q.2.1 ≤ (s+t)/2} :=
      measurableSet_le measurable_snd.fst measurable_const
    have he : gridWeight L (n+1) s t = fun q =>
        if q.2.1 ≤ (s+t)/2 then gridWeight L n s ((s+t)/2) q else
          gridWeight L n ((s+t)/2) t q := by
      funext q
      by_cases h : q.2.1 ≤ (s+t)/2 <;> simp [gridWeight,cell,h]
    rw [he]
    exact (ih hs h₁ (h₂.trans ht)).ite hm (ih (hs.trans h₁) h₂ ht)

lemma grid_int (hl : Trace Q ℱ T L L₀) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (n : ℕ) (hi : Integrable D (roll Q a s t)) :
    Integrable (fun q => gridWeight L n s t q * D q) (roll Q a s t) := by
  obtain ⟨B,hB⟩ := hl.bound
  apply hi.bdd_mul (c := B) (grid_meas hl hs hst ht n).aestronglyMeasurable
  filter_upwards [roll_event hB a s t,roll_time Q a s t] with q hw hq
  rw [Real.norm_eq_abs]
  exact hw _ (Icc_subset_Icc hs ht (cells n hq).1)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.roll_add
#print axioms StableHeat.Growth.Sampling.Quadratic.grid_meas
#print axioms StableHeat.Growth.Sampling.Quadratic.grid_int

