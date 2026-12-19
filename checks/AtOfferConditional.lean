import checks.SingleOffer

noncomputable section
namespace StableHeat.Selection.Randomized
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {e : ℕ → ℝ}

local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}
variable {u u' : Coins} {g₀ : E → Coins}


variable {F : World → Coins → Mark → Prop}

variable {D₀ : Set (World × Coins)}

lemma cost_events (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (hf : Affordable a d B C (widened U))
    (hm : MeasurableSet[info U a d μ i] D₀) (hs : D₀ ⊆ atOffer U a d μ i) :
    (∫⁻ v in D₀, laterOffers U a d μ B i v ∂sample a) ≤
      ENNReal.ofReal (feeCap a C U) * sample a D₀ := by
  have hg := info_le U a d μ i _ hm
  obtain ⟨A,hA,he⟩ := MeasurableSpace.measurableSet_comap.mp hm
  rw [← one_fee ha he hs hg,← one_count ha he hs hg]
  exact (markedAt_seen U a d μ i hA).fee_bound ha hl hd hf

theorem cond_bound_on {Ω : Type*} {m₀ : MeasurableSpace Ω} {m : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] {A : Set Ω} {Z : Ω → ℝ≥0∞} {b : ℝ≥0∞}
    (hm : m ≤ m₀) (hA : MeasurableSet[m] A)
    (h : ∀ D, MeasurableSet[m] D → D ⊆ A → (∫⁻ v in D, Z v ∂P) ≤ b * P D) :
    ∀ᵐ v ∂P, v ∈ A → condLExp m P Z v ≤ b := by
  have he : (A.indicator (condLExp m P Z)) ≤ᵐ[P] (fun _ => b) := by
    apply ae_le_of_ae_le_trim (hm := hm)
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := P.trim hm)
      ((measurable_condLExp _ P Z).indicator hA)
    intro s hs _
    rw [lintegral_indicator hA,Measure.restrict_restrict hA,
      setLIntegral_condLExp_trim hm P Z (hA.inter hs),setLIntegral_const,
      trim_measurableSet_eq hm hs]
    exact (h _ (hA.inter hs) inter_subset_left).trans
      (mul_le_mul_right (measure_mono inter_subset_right) _)
  filter_upwards [he] with v hv hmem
  rwa [indicator_of_mem hmem] at hv

theorem cost_conditional (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (hf : Affordable a d B C (widened U)) (μ : State) :
    ∀ᵐ v ∂sample a, ∀ i, v ∈ atOffer U a d μ i →
      condLExp (info U a d μ i) (sample a) (laterOffers U a d μ B i) v ≤
        ENNReal.ofReal (feeCap a C U) :=
  ae_all_iff.mpr fun i => cond_bound_on (info_le U a d μ i) (knows_offer ..)
    (fun _ hm hs => cost_events ha hl hd hf hm hs)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.cost_events
#print axioms StableHeat.Selection.Randomized.cond_bound_on
#print axioms StableHeat.Selection.Randomized.cost_conditional

