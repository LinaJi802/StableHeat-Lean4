import checks.PackedRankRow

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

variable {V : ℕ → Outcome → ℝ}

/-- An integrable multiplier and a pathwise bound on arbitrary partial
sums justify both exchanges in the counting argument. -/
lemma weighted_sum (hx : Measurable X) (hn : 0 ≤ᵐ[sample a] X) (hi : Integrable X (sample a))
    (hm : ∀ k, Measurable (V k)) (hp : ∀ k o, 0 ≤ V k o)
    (hb : ∀ᵐ o ∂sample a, ∀ t : Finset ℕ, ∑ k ∈ t, V k o ≤ C) :
    let Y := fun o => X o * ∑' k, V k o
    Integrable Y (sample a) ∧
    HasSum (fun k => ∫ o, X o * V k o ∂sample a) (∫ o, Y o ∂sample a) ∧
    (∫ o, Y o ∂sample a) ≤ C * ∫ o, X o ∂sample a := by
  intro Y
  have hm' : Measurable Y := hx.mul (Measurable.tsum hm)
  have he : ∀ᵐ o ∂sample a, 0 ≤ Y o ∧ Y o ≤ C * X o := by
    filter_upwards [hn,hb] with o ho ho'
    refine ⟨mul_nonneg ho (tsum_nonneg (fun k => hp k o)),?_⟩
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le (fun k => hp k o) ho') ho
  have hi' : Integrable Y (sample a) := by
    refine (hi.const_mul C).mono' hm'.aestronglyMeasurable ?_
    filter_upwards [he] with o ho
    rw [Real.norm_of_nonneg ho.1]
    exact ho.2
  have hf : ∀ᵐ o ∂sample a, HasSum (fun k => X o * V k o) (Y o) := by
    filter_upwards [hb] with o ho
    exact (summable_of_sum_le (f := fun k => V k o) (fun k => hp k o) ho).hasSum.mul_left _
  refine ⟨hi',?_,?_⟩
  · refine hasSum_integral_of_dominated_convergence (fun k o => X o * V k o)
      (fun k => (hx.mul (hm k)).aestronglyMeasurable) ?_ ?_ ?_ hf
    · intro k
      filter_upwards [hn] with o ho
      exact le_of_eq (Real.norm_of_nonneg (mul_nonneg ho (hp k o)))
    · exact hf.mono fun _ h => h.summable
    simpa only [tsum_mul_left] using hi'
  rw [← integral_const_mul]
  exact integral_mono_ae hi' (hi.const_mul _) (he.mono fun _ h => h.2)

variable (hs : Setup a d μ B K H U)
include hs

theorem row_moment (i l : ℕ) :
    let Y := fun o => finished U a d μ B K i o * rowTotal U a d μ B K i l o
    Integrable Y (sample a) ∧
    HasSum (fun k => ∫ o, finished U a d μ B K i o * rowWeight U a d μ B K i l k o ∂sample a)
      (∫ o, Y o ∂sample a) ∧
    (∫ o, Y o ∂sample a) ≤ K*(4:ℝ)^B*(grid l)^B *
      ∫ o, finished U a d μ B K i o ∂sample a :=
  weighted_sum (finished_meas ..) (finished_nn hs i) (finished_int hs i)
    (row_meas U a d μ B K i l) (row_nn U a d μ B K i l) ((good_list hs.ha U.j).mono fun _ h => row_bound hs i l h.choose_spec)

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.weighted_sum
#print axioms StableHeat.Cut.Ranked.row_moment

