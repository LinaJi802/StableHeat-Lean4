import checks.SelectedInsertion

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

/-- A bound at the second time for two fixed marked points inserted
in a fresh sample. It must hold under every past test. -/
def AfterInsertion (a d : ℝ) (μ : State) (j : ℕ) (I : Outcome → Mark → Mark → Prop)
    (F G : Outcome → Mark → Mark → ℝ≥0∞) (r : ℝ≥0∞) :=
  ∀ {p q : Mark} {c : Coins} {A : Set World},
    (∀ i, c i ∈ Ioo (0:ℝ) 1) → eligible a j p → eligible a j q → p.1 < q.1 →
    (∀ᵐ w ∂base a, TwoPaths a d μ j w p q) → MeasurableSet[flow a q.1] A → A.Nonempty →
    (∀ w ∈ A, I (mark a (mark a w p) q,c) p q) →
    twice a p q A (atCoins F c) ≤ r * twice a p q A (atCoins G c)

def AtRanks (a : ℝ) (j : ℕ) (I : Outcome → Mark → Mark → Prop)
    (F G : Outcome → Mark → Mark → ℝ≥0∞) (r : ℝ≥0∞) :=
  ∀ {i k : ℕ} {A : Set Outcome}, Trace a j k A →
    (∫⁻ o in A, selectedValue a j i k I F o ∂sample a) ≤
    r * ∫⁻ o in A, selectedValue a j i k I G o ∂sample a

variable {R : ℝ≥0∞}

theorem lift_pair (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : Early a I) (hf : BorelValue F) (hg : BorelValue G) (hr : R ≠ ∞)
    (h : AfterInsertion a d μ j I F G R) :
    AtRanks a j I F G R := by
  intro i k A hA
  rw [selected_insertion ha _ _ _ hA.meas hi.borel hf,
    selected_insertion ha _ _ _ hA.meas hi.borel hg,← lintegral_const_mul' _ _ hr]
  refine lintegral_mono_ae ?_
  filter_upwards [in_range] with c hc
  rw [← lintegral_const_mul' _ _ hr]
  refine lintegral_mono_ae ?_
  filter_upwards [two_paths ha hd μ j] with p hp
  rw [← lintegral_const_mul' _ _ hr]
  by_cases he : eligible a j p
  · refine lintegral_mono_ae ?_
    filter_upwards [hp he] with q hq
    rcases (insertEvent a j i k A I c p q).eq_empty_or_nonempty with e|e
    · rw [e,empty_twice]
      exact zero_le
    obtain ⟨w,hw⟩ := e
    have hh := hw.2.2.1.1
    have ht := hw.2.2.2.1
    exact h hc he hh ht (hq hh ht) (request_past hA hi i ht c) ⟨w,hw⟩
      (fun w h' => h'.2.2.2.2)
  refine lintegral_mono fun q => ?_
  rw [inserted_empty (fun h => he h.1),empty_twice]
  exact zero_le

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.lift_pair

