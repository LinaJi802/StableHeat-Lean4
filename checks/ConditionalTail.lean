import checks.FutureAtOffer
import checks.AtOfferConditional

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

variable {A : Set Record} {D : Set (World × Coins)} {W : Set World} {V : Set Coins}
  {F₁ : World → Coins → Mark → Prop}

theorem future_conditional (ha : a ∈ Ioo (1:ℝ) 2) (U d μ)
    {φ : World × Coins → ℝ≥0∞} (hφ : Measurable φ) :
    ∀ᵐ v ∂sample a, ∀ i, v ∈ atOffer U a d μ i →
      condLExp (info U a d μ i) (sample a) (φ ∘ laterSample U a i) v =
        ∫⁻ w, φ w ∂sample a := by
  refine ae_all_iff.mpr fun i => ?_
  let A := atOffer U a d μ i
  let P := sample a
  let X := φ ∘ laterSample U a i
  let b := ∫⁻ w, φ w ∂P
  have hm := info_le U a d μ i
  have hA := knows_offer U a d μ i
  have he : A.indicator (condLExp (info U a d μ i) P X) =ᵐ[P] A.indicator (fun _ => b) := by
    apply ae_eq_of_ae_eq_trim (hm := hm)
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := P.trim hm)
      ((measurable_condLExp _ P X).indicator hA)
      (measurable_const.indicator hA)
    intro s hs _
    have hl := fresh_at_offer ha (hA.inter hs) inter_subset_left
    rw [lintegral_indicator hA,lintegral_indicator hA,Measure.restrict_restrict hA,
      setLIntegral_condLExp_trim hm P X (hA.inter hs),setLIntegral_const,
      trim_measurableSet_eq hm (hA.inter hs)]
    change (∫⁻ v in A ∩ s, φ (laterSample U a i v) ∂sample a) =
      (∫⁻ w, φ w ∂sample a) * sample a (A ∩ s)
    rw [← lintegral_map hφ hl.measurable,hl.map_eq,lintegral_smul_measure,
      smul_eq_mul,mul_comm]
  filter_upwards [he] with v hv hmem
  rwa [indicator_of_mem hmem,indicator_of_mem hmem] at hv

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.future_conditional

