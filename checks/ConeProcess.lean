import checks.TransitMean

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

lemma cone_transit (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (t x : ℝ) :
    Transit t (cone a (t+h) x) (react a (cone a (t+h) x)) := by
  obtain ⟨hm,F,hF,he⟩ := cone_flow ha x (show t < t+h by linarith)
  refine ⟨hm,hm.pow_const a,⟨F,_,hF,?_⟩,?_⟩
  · intro s hs
    refine ⟨he s hs,?_⟩
    rw [react,react,he s hs]
  intro s hs l hl U μ hu
  have h₁ : Tendsto (fun r => t+h-r) l (𝓝 (t+h-s)) :=
    tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds) |>.const_sub _
  exact Laplace.moving_lim ha hu h₁ (by linarith [hs.2]) _

lemma cone_process [IsProbabilityMeasure P] (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h)
    (H : Segment N μ X ξ t) (ht : 0 ≤ t) (x : ℝ) :
    Process P N t 1 (currentExp X (cone a (t+h) x)) (previousExp X (cone a (t+h) x))
      0 (expJump a X (cone a (t+h) x) ξ) := by
  refine ((cone_transit ha hh t x).process H ha ht).drift ?_
  filter_upwards with q
  simp only [expFee,allocate,expSpeed,gen,react,sub_self,mul_zero,zero_mul,Pi.zero_apply]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.cone_transit
#print axioms StableHeat.Growth.Sampling.Quadratic.cone_process

