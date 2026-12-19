import checks.IntegratedEvaluation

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

variable {τ : Ω → ℝ} {ρ : Ω × Mark → ℝ≥0∞}
open Joint
variable [IsProbabilityMeasure P] (hf : Transit T f d) (H : Segment N μ X ξ T)
  (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ T)

def levyCost (a : ℝ) (f : Surface) (ξ : Density Ω) (q : Ω × Mark) :=
  κ (shock a f ξ q)

def expRate (a : ℝ) (X : Path Ω) (f d : Surface) (ξ : Density Ω) (q : Ω × Mark) :=
  pastValue (previousExp X f) q * (levyCost a f ξ q - allocate (prev X d) q)

def linOffset (a : ℝ) (X : Path Ω) (f d : Surface) (ξ : Density Ω) (q : Ω × Mark) :=
  allocate (prev X d) q - shock a f ξ q

include hf H in
omit [IsProbabilityMeasure P] in
lemma Transit.cost_mark : MarkReal ℱ (levyCost a f ξ) :=
  (shock_mark hf.meas H.predictable a).unary (f := κ) (by unfold κ; fun_prop)

include hf H ha in
omit [IsProbabilityMeasure P] in
lemma Transit.rate_mark : MarkReal ℱ (expRate a X f d ξ) :=
  (earlier_exp H ha hf.meas).mark.mul
    ((hf.cost_mark H).sub (allocate_mark (earlier_eval H ha hf.term)))

include hf H ha ht in
lemma Transit.cost :
    Integrable (levyCost a f ξ) (roll P a 0 T) ∧
      pace a (levyCost a f ξ) =ᵐ[clock P 0 T] prev X (fun s => Growth.source a (f s)) := by
  have hv : ∀ᵐ q ∂clock P 0 T, Integrable (panel (levyCost a f ξ) q) (marks a) ∧
      pace a (levyCost a f ξ) q = prev X (fun s => Growth.source a (f s)) q := by
    filter_upwards [clock_time P 0 T,clock_represents H ha ht] with q hq hp
    simp only [pace,panel,levyCost,shock,prev,previousEval]
    exact shock_integral (μ := preState X (q.2,q.1)) (m := ξ q.2 q.1)
      (φ := f q.2) ha (hf.data (Ioc_subset_Icc_self hq)) hp
  have he := hv.mono fun _ h => h.2
  exact ⟨roll_nonneg (hf.cost_mark H).meas (fun _ => κ_nn _) (hv.mono fun _ h => h.1)
    ((hf.source_int H ha ht).1.congr (EventuallyEq.symm he)),he⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.cost_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.rate_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.cost

