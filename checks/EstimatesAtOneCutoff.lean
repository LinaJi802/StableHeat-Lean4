import checks.LiteralMoments
import checks.ExactTurnAtAllRanks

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


/-- Every statement concerns the same cut-off and rule. The hit event in
the conditional probabilities and the count tests every real age. -/
structure RowEstimates (a d : ℝ) (μ : State) (B K C : ℝ) (H : Target) (U : Rule) : Prop where
  parameters : Setup a d μ B K H U
  value_lower : C ≤ ∫ o, value U a d μ B K o ∂sample a
  complete : (usual a).IsComplete (law a)
  right : (usual a).IsRightContinuous
  coins_at_zero : Measurable[usual a 0] (fun o => (forget (sample a) o).2)
  times :
    ∀ᵐ o ∂law a, ∀ k,
      (arrival a U.j k o = ⊤ ↔ ¬ occurs a U.j k (forget (sample a) o).1) ∧
      (occurs a U.j k (forget (sample a) o).1 →
        arrival a U.j k o = ↑(slot a U.j k (forget (sample a) o)).1 ∧
        incoming a U.j k o = recent (slot a U.j k (forget (sample a) o)).1
          (N (forget (sample a) o).1))
  future : ∀ k (D : Set (Draw a)), MeasurableSet[throughArrival a U.j k] D →
    ((law a).restrict (D ∩ {o | arrival a U.j k o ≠ ⊤})).map
      (fun o => recent (slot a U.j k (forget (sample a) o)).1 (N (forget (sample a) o).1)) =
      law a (D ∩ {o | arrival a U.j k o ≠ ⊤}) • (base a).map N
  preserves : ∀ i, MeasurePreserving (Randomized.T a U.j i) (sample a) (sample a)
  change : ∀ i,
    ∀ᵐ o ∂sample a, let o' := Randomized.T a U.j i o
      Randomized.T a U.j i o' = o ∧
      (o' ∈ singleAccepted U a d μ B K i ↔ o ∈ singleAccepted U a d μ B K i) ∧
      (slot a U.j i o').1 = (slot a U.j i o).1 ∧
      (slot a U.j i o').2.1 = (slot a U.j i o).2.1 ∧
      compared a d μ U.j i o' = compared a d μ U.j i o ∧
      N o'.1 + Measure.dirac (slot a U.j i o) = N o.1 + Measure.dirac (slot a U.j i o')
  invariant :
    ∀ᵐ o ∂sample a, ∀ i,
      (actualSuccess U a d μ B K H i (Randomized.T a U.j i o) ↔
        actualSuccess U a d μ B K H i o)
  displacement :
    ∀ᵐ o ∂sample a, ∀ i, actualSuccess U a d μ B K H i o →
      H.z * (2:ℝ)^(-H.β)/4 ≤ |Area.cutoff a μ d (turn a U.j i o.1) - Area.cutoff a μ d o.1|
  conditional :
    ∀ᵐ o ∂law a, ∀ i,
      ((law a)[liftValue a (unitEvent (literalSuccess U a d μ B K H i)) |
        throughArrival a U.j i] o ∈
      Icc (lowRate H * liftValue a (initialClaim U a d μ B K i) o)
        (highRate H * liftValue a (initialClaim U a d μ B K i) o)) ∧
      ((law a)[liftValue a (finished U a d μ B K i) | throughArrival a U.j i] o =
        liftValue a (initialClaim U a d μ B K i) o) ∧
      ∀ k l, forget (sample a) o ∈ pairEvent U a d μ B K i k l →
        (law a)[liftValue a (unitEvent (literalJoined U a d μ B K H i k)) | throughArrival a U.j k] o ≤
          rate H a U l * liftValue a (readPair a U.j i k (massNow U a d μ)) o ∧
        ((law a)[liftValue a (finished U a d μ B K i) | information a U.j k] o =
          liftValue a (readPair a U.j i k (massNow U a d μ)) o)
  short : ∀ i k l,
    let D := shortEvent U a d μ B K H i k l
    let J := liftValue a (unitEvent (literalJoined U a d μ B K H i k))
    let Z := liftValue a (D.indicator (readPair a U.j i k (testedPair U a d μ H l)))
    let R := liftValue a (readPair a U.j i k (pairCapital U a d μ))
    ∀ᵐ o ∂law a, forget (sample a) o ∈ D →
      (law a)[Z | throughArrival a U.j k] o ≤ exp 1 * R o ∧
      (law a)[J | throughArrival a U.j k] o ≤
        pauseFactor H l * (law a)[Z | throughArrival a U.j k] o ∧
      pauseFactor H l * (law a)[Z | throughArrival a U.j k] o ≤
        pauseFactor H l * exp 1 * R o
  integrable :
    Integrable (literalCount U a d μ B K H) (sample a) ∧
    Integrable (fun o => literalCount U a d μ B K H o ^ 2) (sample a)
  moments :
    let ES := ∫ v, literalCount U a d μ B K H v ∂sample a
    let ET := ∫ v, (terminalSum U a d μ B K v).toReal ∂sample a
    let EM := ∫ v, (totalMass U a d μ B K v).toReal ∂sample a
    let ESQ := ∫ v, literalCount U a d μ B K H v ^ 2 ∂sample a
    let R := ∑' i : ℕ, grid i^(B-H.power)
    let L := 2 * rowConstant a B K H U.H
    Summable (fun i : ℕ => grid i^(B-H.power)) ∧
    lowRate H*C ≤ ES ∧ ET = EM ∧
    ESQ ≤ ES + L*R*ET ∧
    ES + L*R*ET = ES + L*R*EM ∧
    ES + L*R*EM ≤ secondBound a B K H U.H
  departure : ∀ {Z : World → ℝ} {r : ℝ},
    2*radius a U.j ≤ r → Concentration.known r Z → Measurable Z →
    let ES := ∫ v, literalCount U a d μ B K H v ∂sample a
    let V := deviation a μ d H Z
    let J := ∫ o in Prod.fst ⁻¹' V, literalCount U a d μ B K H o ∂sample a
    lowRate H*C ≤ ES ∧ ES ≤ 2 * J ∧
      2 * J ≤ 2 * √(secondBound a B K H U.H) * √((base a).real V)

theorem estimates_for_one_row (hs : Setup a d μ B K H U) (hj : 2 ≤ U.j)
    (he : C ≤ ∫ v, value U a d μ B K v ∂sample a) :
    RowEstimates a d μ B K C H U := by
  refine ⟨hs,he,complete_history a,right_history a,?_,all_arrival_times hs.ha _,
    fun _ _ h => future_at_actual_time hs.ha h,T_by_conditioning hs.ha U.j,
    unchanged_at_rank hs.ha U d μ B K,literal_stable hs.ha U d μ B K H,?_,
    all_literal hs,short_literal hs,literal_integrable hs,literal_second hs he,
    fun hr hf hm => literal_deviation hs hj hr hf hm he⟩
  · exact (read_coins a 0).comp (augment_adapted (sample a) (histories a) 0)
  filter_upwards [actual_at_ranks hs.ha hs.hd.1 U μ B K H,displacement_all hs hj]
    with o ho hv i hi
  exact hv i ((ho i).mpr hi)

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.estimates_for_one_row

