import checks.RationalDebut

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

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


variable {U : Ω → ℝ} {𝒜 : ℚ → Set Ω}

/-- For a tilted measure the original filtration need not be complete. -/
def Known (Q : Measure Ω) (ℱ : Filtration ℝ m) (r : ℝ) (A : Set Ω) :=
  ∃ B : Set Ω, MeasurableSet[ℱ r] B ∧ ∀ᵐ w ∂Q, w ∈ B ↔ w ∈ A

lemma Known.congr {A' : Set Ω} (h : Known Q ℱ r A) (he : ∀ᵐ w ∂Q, w ∈ A ↔ w ∈ A') :
    Known Q ℱ r A' := by
  obtain ⟨B,hb,hh⟩ := h
  exact ⟨B,hb,(hh.and he).mono fun _ hw => hw.1.trans hw.2⟩

lemma Known.union {A' : Set Ω} (h : Known Q ℱ r A) (h' : Known Q ℱ r A') :
    Known Q ℱ r (A ∪ A') := by
  obtain ⟨B,hb,hh⟩ := h
  obtain ⟨C,hc,hg⟩ := h'
  exact ⟨B ∪ C,hb.union hc,(hh.and hg).mono fun _ hw => or_congr hw.1 hw.2⟩

theorem cutoff_version [ℱ.IsRightContinuous] (ht : 0 ≤ T)
    (hr : ∀ᵐ w ∂Q, U w ∈ Icc (0:ℝ) T)
    (ha : ∀ r ∈ Ioc (0:ℝ) T, Known Q ℱ r {w | U w < r}) :
    ∃ σ, Cutoff ℱ T σ ∧ σ =ᵐ[Q] U := by
  have hA (q : ℚ) : ∃ A, ((q:ℝ) ∈ Ioc 0 T → MeasurableSet[ℱ q] A) ∧
      ∀ᵐ w ∂Q, (q:ℝ) ∈ Ioc 0 T → (w ∈ A ↔ U w < q) := by
    by_cases h : (q:ℝ) ∈ Ioc 0 T
    · obtain ⟨A,hm,he⟩ := ha _ h
      exact ⟨A,fun _ => hm,he.mono fun _ hw _ => hw⟩
    exact ⟨∅,fun hn => (h hn).elim,ae_of_all _ fun _ hn => (h hn).elim⟩
  choose 𝒜 hm he using hA
  have hc := debut_stop ht hm
  refine ⟨_,hc,?_⟩
  filter_upwards [hr,ae_all_iff.mpr he] with w hw hh
  apply le_antisymm
  · by_contra! hn
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hn
    have hu : (q:ℝ) ∈ Ioc 0 T := ⟨hw.1.trans_lt hq,hq'.le.trans (hc.range w).2⟩
    have hi : (q:ℝ) ∈ dates T 𝒜 w := Or.inr ⟨q,rfl,hu,(hh q hu).mpr hq⟩
    exact hq'.not_ge (csInf_le ⟨0,dates_lo ht 𝒜 w⟩ hi)
  · apply le_csInf (show (dates T 𝒜 w).Nonempty from ⟨T,Or.inl rfl⟩)
    rintro r (rfl|⟨q,rfl,hq,hy⟩)
    · exact hw.2
    exact ((hh q hq).mp hy).le

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Known.congr
#print axioms StableHeat.Growth.Sampling.Quadratic.Known.union
#print axioms StableHeat.Growth.Sampling.Quadratic.cutoff_version

