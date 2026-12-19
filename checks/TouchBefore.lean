import checks.InverseClock

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {E : ℝ} {K Z : ℝ → ℝ}

def hitBefore (l r : ℝ) (K Z : ℝ → ℝ) :=
  ∃ v ∈ Ico (l/2) r, (9*v ≤ ∫ t in Ioc (l/2) v, K t) ∨ v/4 ≤ Z v

lemma omega_before :
    omega l E K Z < r ↔ E < r ∨ hitBefore l r K Z := by
  have hh : E ∈ triggers l E (running l E K) Z := Or.inl rfl
  have hlo : BddBelow (triggers l E (running l E K) Z) := by
    refine ⟨min E (l/2),?_⟩
    rintro t (rfl | ⟨h,_⟩)
    · exact min_le_left _ _
    exact (min_le_right _ _).trans h
  by_cases hm : E < r
  · exact iff_of_true ((csInf_le hlo hh).trans_lt hm) (Or.inl hm)
  rw [or_iff_right hm]
  have hc (v) (hv : v < r) :
      running l E K v = ∫ t in Ioc (l/2) v, K t := by
    rw [running,min_eq_left (hv.le.trans (not_lt.mp hm))]
  constructor
  · intro h
    obtain ⟨v,hv,ht⟩ := exists_lt_of_csInf_lt (Set.nonempty_of_mem hh) h
    obtain ⟨hv₁,hv₂⟩ := hv.resolve_left (ht.trans_le (not_lt.mp hm)).ne
    rw [contacts,hc _ ht] at hv₂
    exact ⟨v,⟨hv₁,ht⟩,hv₂⟩
  rintro ⟨v,hv,hc'⟩
  refine lt_of_le_of_lt (csInf_le hlo (show v ∈ triggers l E (running l E K) Z from
    Or.inr ⟨hv.1,?_⟩)) hv.2
  rwa [contacts,hc _ hv.2]

lemma omega_range (hl : 0 ≤ l) (he : 0 ≤ E) : omega l E K Z ∈ Icc 0 E := by
  have hh : E ∈ triggers l E (running l E K) Z := Or.inl rfl
  have hlo : 0 ∈ lowerBounds (triggers l E (running l E K) Z) := by
    rintro t (rfl | ⟨h,_⟩)
    · exact he
    exact (div_nonneg hl (by norm_num)).trans h
  exact ⟨le_csInf (Set.nonempty_of_mem hh) hlo,csInf_le ⟨0,hlo⟩ hh⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.omega_before
#print axioms StableHeat.Growth.Sampling.omega_range

