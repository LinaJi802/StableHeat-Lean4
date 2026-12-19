import checks.QuadraticChain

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
variable {U U₀ M M₀ : Track Ω} {E : Fee Ω}

def flat (c : ℝ) : Track Ω := fun _ _ => c

theorem trace_flat (Q : Measure Ω) (ℱ : Filtration ℝ m) (T c : ℝ) :
    Trace Q ℱ T (flat c) (flat c) :=
  ⟨⟨|c|,ae_of_all _ fun _ _ _ => le_rfl⟩,fun _ _ => measurable_const,measurable_const,
    ae_of_all _ fun _ _ _ => tendsto_const_nhds,ae_of_all _ fun _ _ _ => tendsto_const_nhds⟩

lemma mean_flat (Q : Measure Ω) (ℱ : Filtration ℝ m) (a T c : ℝ) :
    Mean Q ℱ a T (flat c) 0 := by
  refine ⟨integrable_zero _ _ _,fun s t _ _ _ W _ => ?_⟩
  simp [value,bill,flat,move]

theorem constant (Q : Measure Ω) (N : Noise a P ℱ) (T : ℝ) (ρ : Ω × Mark → ℝ≥0∞)
    (c : ℝ) : Process Q N T ρ (flat c) (flat c) 0 0 := by
  refine ⟨trace_flat Q ℱ T c,⟨measurable_const,ae_of_all _ fun _ _ _ _ => sub_self _⟩,
    mean_flat Q ℱ a T c,?_,?_⟩
  · rw [show bracket ρ 0 = 0 from funext fun q => by simp [bracket,impulse]]
    exact integrable_zero _ _ _
  rw [show secondBill ρ (flat c) 0 0 = 0 from funext fun q => by simp [secondBill,bracket,impulse]]
  exact mean_flat Q ℱ a T (c^2)

lemma Process.drift [SFinite Q] (hx : Process Q N T ρ X X₀ D J)
    (he : D =ᵐ[roll Q a 0 T] E) : Process Q N T ρ X X₀ E J := by
  refine ⟨hx.trace,hx.points,hx.mean.congr he,hx.energy,hx.square.congr ?_⟩
  filter_upwards [he] with q hq
  rw [secondBill,secondBill,hq]

lemma Process.flow (hx : Process Q N T ρ X X₀ D J)
    (hm : Mean Q ℱ a T X E) (hs : Mean Q ℱ a T (mainSquare X) (secondBill ρ X₀ E J)) :
    Process Q N T ρ X X₀ E J :=
  ⟨hx.trace,hx.points,hm,hx.energy,hs⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.constant
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.drift

