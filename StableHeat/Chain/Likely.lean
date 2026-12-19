import StableHeat.Chain.Cross

/-! Explicit failure budgets. The good event can be restricted further on a null set. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}

open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j l₀ : ℕ} {D₀ : ℝ → Ω → ℝ} {Z : ℕ → Ω → ℝ}


def Likely (P : Measure Ω) (ε : ℝ) (p : Ω → Prop) := P.real {ω | ¬p ω} ≤ ε

namespace Likely
variable {p₁ p₂ : Ω → Prop}

lemma and (h₁ : Likely P ε p₁) (h₂ : Likely P δ p₂) :
    Likely P (ε+δ) (fun ω => p₁ ω ∧ p₂ ω) := by
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  refine measureReal_mono ?_
  intro ω
  simp only [mem_ofPred_eq,mem_union]
  tauto

omit [IsProbabilityMeasure P] in
lemma all (h₁ : ∀ᵐ ω ∂P, p₁ ω) : Likely P 0 p₁ :=
  le_of_eq (by rw [Measure.real,ae_iff.mp h₁,ENNReal.toReal_zero])

lemma mono (h : Likely P ε p₁) (he : ∀ ω, p₁ ω → p₂ ω) : Likely P ε p₂ :=
  (measureReal_mono (s₁ := {ω | ¬p₂ ω}) (s₂ := {ω | ¬p₁ ω})
    (fun ω hn => mt (he ω) hn)).trans h

omit [IsProbabilityMeasure P] in
lemma weaken (h : Likely P ε p₁) (he : ε ≤ δ) : Likely P δ p₁ :=
  le_trans h he

lemma lift (h : Likely P ε p₁) (he : ∀ᵐ ω ∂P, p₁ ω → p₂ ω) : Likely P ε p₂ :=
  ((h.and (all he)).mono (fun _ h₀ => h₀.2 h₀.1)).weaken (by simp)

lemma lower (h : Likely P ε p₁) : 1-ε ≤ P.real {ω | p₁ ω} := by
  have hu := measureReal_union_le (μ := P) {ω | p₁ ω} {ω | p₁ ω}ᶜ
  rw [union_compl_self,probReal_univ] at hu
  change P.real {ω | p₁ ω}ᶜ ≤ ε at h
  linarith

lemma of_lower (hm : MeasurableSet {ω | p₁ ω}) (hl : 1-ε ≤ P.real {ω | p₁ ω}) :
    Likely P ε p₁ := by
  change P.real {ω | p₁ ω}ᶜ ≤ ε
  rw [probReal_compl_eq_one_sub hm]
  linarith

end Likely

def PrefixBound (Z : ℕ → Ω → ℝ) (J : ℕ) (δ C : ℝ) (ω : Ω) :=
  ∀ l ≤ J, ∀ i < l, |partialSum Z l ω - partialSum Z i ω| ≤ δ*l+C

omit [IsProbabilityMeasure P] in
lemma prefix_meas (hm : ∀ j < J, Measurable (Z j)) (δ C) :
    MeasurableSet {ω | PrefixBound Z J δ C ω} := by
  have h (j) (hj : j ≤ J) : Measurable (partialSum Z j) :=
    Finset.measurable_sum _ fun i hi => hm i ((Finset.mem_range.mp hi).trans_le hj)
  simp only [PrefixBound,ofPred_forall]
  refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun hl =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
      measurableSet_le ?_ measurable_const
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((h l hl).sub (h i (hi.le.trans hl))).norm

lemma Fluct.likely (h : Fluct P Z J C r) (hm : ∀ j < J, Measurable (Z j))
    (hd : 0 < δ) (he : 0 < ε) :
    Likely P ε (PrefixBound Z J δ (prefixAllowance (scatter C r) δ ε)) :=
  Likely.of_lower (prefix_meas hm ..) (h.simultaneous hd he)

omit m in
lemma PrefixBound.one {ω : Ω} (h : PrefixBound Z J δ C ω) (hc : 0 ≤ C) (hj : j ≤ J) :
    partialSum Z j ω ≤ δ*j+C := by
  rcases j.eq_zero_or_pos with e|e
  · subst j; simpa [partialSum]
  · simpa [partialSum] using (le_abs_self _).trans (h j hj 0 e)

lemma prefix_nn (C : ℝ) (hd : 0 < δ) (he : 0 < ε) : 0 ≤ prefixAllowance C δ ε := by
  unfold prefixAllowance; positivity

end StableHeat.Growth
