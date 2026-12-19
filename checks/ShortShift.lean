import checks.ShortTrace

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

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

variable {U U₀ V V₀ : Track Ω} {E M : Fee Ω} {q : Ω × Mark}

variable {Q' : Measure Ω} {ρ' : Ω × Mark → ℝ≥0∞}
lemma PastLaw.short (h : PastLaw Q Q' ℱ T (high L)) (hl : Trace Q ℱ t L L₀)
    (ht : t ∈ Icc (0:ℝ) T) :
    PastLaw Q Q' ℱ t (high L) := by
  have hi : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨ht.1,h.ac,fun _ hr => h.sections _ (hi hr),
    fun _ hr => h.past _ (hi hr),⟨C,hC,?_⟩,?_⟩
  · filter_upwards [hb] with w hw r hr
    exact hw _ (hi hr)
  filter_upwards [hl.right] with w hw r hr
  have hm := Ioc_subset_Icc_self hr
  exact (ENNReal.continuous_ofReal.tendsto _).comp ((hw r hm).comp (look_limit hm))

lemma Shift.short [SFinite Q] (S : Shift Q Q' N T ρ ρ' L L₀ I)
    (ht : t ∈ Icc (0:ℝ) T) : Shift Q Q' N t ρ ρ' L L₀ I := by
  have h := S.mart.short ht.2
  refine ⟨Balance.short S.balance ht,Balance.short S.tilted ht,
    PastLaw.short S.history h.trace ht,h,?_,ae_mono (roll_le Q a le_rfl ht.2) S.relative⟩
  filter_upwards [S.nn] with w hw r hr
  exact hw _ (Icc_subset_Icc_right ht.2 hr)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.PastLaw.short
#print axioms StableHeat.Growth.Sampling.Quadratic.Shift.short

