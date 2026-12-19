import checks.SingleRankConditional

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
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

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}


lemma conditional_required {A B D E : Set Outcome}
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hd : MeasurableSet[information a j k] (forget (sample a) ⁻¹' D))
    (he : MeasurableSet[information a j k] (forget (sample a) ⁻¹' E))
    (h : ∀ᵐ o ∂sample a, o ∈ D → o ∈ A → o ∈ E ∧ o ∈ B) :
    ∀ᵐ o ∂law a, forget (sample a) o ∈ D →
      (law a)[liftValue a (unitEvent A) | information a j k] o ≤
        (forget (sample a) ⁻¹' E).indicator
          ((law a)[liftValue a (unitEvent B) | information a j k]) o := by
  let F := forget (sample a)
  have hi : Integrable ((F ⁻¹' D).indicator (liftValue a (unitEvent A))) (law a) :=
    (lift_integrable (unit_int a ha)).indicator (information_le a j k _ hd)
  have hj : Integrable ((F ⁻¹' E).indicator (liftValue a (unitEvent B))) (law a) :=
    (lift_integrable (unit_int a hb)).indicator (information_le a j k _ he)
  have hh : (F ⁻¹' D).indicator (liftValue a (unitEvent A)) ≤ᵐ[law a]
      (F ⁻¹' E).indicator (liftValue a (unitEvent B)) := by
    filter_upwards [(completion_preserves (sample a)).quasiMeasurePreserving.ae h] with o ho
    have h₀ : 0 ≤ (F ⁻¹' E).indicator (liftValue a (unitEvent B)) o :=
      indicator_nonneg (fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _) _
    by_cases hv : F o ∈ D
    · rw [indicator_of_mem (show o ∈ F ⁻¹' D from hv)]
      change A.indicator (fun _ => (1:ℝ)) (F o) ≤ _
      by_cases hu : F o ∈ A
      · obtain ⟨he',hb'⟩ := ho hv hu
        rw [indicator_of_mem hu,indicator_of_mem (show o ∈ F ⁻¹' E from he')]
        exact (indicator_of_mem hb' (fun _ => (1:ℝ))).ge
      rw [indicator_of_notMem hu]
      exact h₀
    rw [indicator_of_notMem (show o ∉ F ⁻¹' D from hv)]
    exact h₀
  filter_upwards [condExp_mono (m := information a j k) hi hj hh,
    condExp_indicator (lift_integrable (unit_int a ha)) hd,
    condExp_indicator (lift_integrable (unit_int a hb)) he] with o ho hu hv hD
  exact (indicator_of_mem (mem_preimage.mpr hD) _).symm.trans_le
    (hu.symm.trans_le (ho.trans_eq hv))

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.conditional_required

