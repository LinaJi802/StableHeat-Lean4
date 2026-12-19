import checks.FromSpeed

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

/-- A moving test and the value of its backward heat operator on the strip.
The flow is written in reversed time, as in Dynkin.mild_on. -/
structure Transit (T : ℝ) (f d : Surface) : Prop where
  meas : Measurable (Function.uncurry f)
  term : Measurable (Function.uncurry d)
  mild : ∃ F D, Flow F D ∧ ∀ s ∈ Icc (0:ℝ) T, f s = F (T-s) ∧ d s = D (T-s)
  vary : ∀ {s : ℝ}, s ∈ Icc (0:ℝ) T → ∀ {l : Filter ℝ}, l ≤ 𝓝[Icc 0 T] s →
    ∀ {U : ℝ → State} {μ : State}, Tendsto U l (𝓝 μ) →
      Tendsto (fun r => transform (f r) (U r)) l (𝓝 (transform (f s) μ))

def currentExp (X : Path Ω) (f : Surface) (s : ℝ) (w : Ω) :=
  transform (f s) (X s w)
def previousExp (X : Path Ω) (f : Surface) (s : ℝ) (w : Ω) :=
  transform (f s) (preState X (s,w))
def previousEval (X : Path Ω) (f : Surface) (s : ℝ) (w : Ω) :=
  SPDE.eval (preState X (s,w)) (f s)

lemma Transit.data (hf : Transit T f d) (hs : s ∈ Icc (0:ℝ) T) : Data (f s) := by
  obtain ⟨F,D,hF,he⟩ := hf.mild
  rw [(he s hs).1]
  exact ⟨hF.base.bb _,hF.nn _⟩

lemma earlier_eval (H : Segment N μ X ξ T) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Measurable (Function.uncurry f)) : Earlier ℱ (previousEval X f) := by
  let _ := pred ℱ
  exact Physical.param_eval (predictable_state H ha) (f := fun q : ℝ × Ω => f q.1)
    (hf.comp (((past_time ℱ).comp measurable_fst).prodMk measurable_snd))

lemma earlier_exp (H : Segment N μ X ξ T) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Measurable (Function.uncurry f)) : Earlier ℱ (previousExp X f) := by
  let _ := pred ℱ
  exact (Measurable.neg (earlier_eval H ha hf)).exp

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.data
#print axioms StableHeat.Growth.Sampling.Quadratic.earlier_eval
#print axioms StableHeat.Growth.Sampling.Quadratic.earlier_exp

