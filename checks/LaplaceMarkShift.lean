import checks.NormalizeLaplace
import checks.RealMultiplier
import checks.StreamTransit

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

variable [IsProbabilityMeasure P]

def laplaceRate (a : ℝ) (f : Surface) (ξ : Density Ω) (q : Ω × Mark) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-shock a f ξ q))

lemma Transit.exp_free (hf : Transit T f (react a f))
    (H : Segment N μ X ξ T) (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ T) :
    Process P N T 1 (currentExp X f) (previousExp X f) 0 (expJump a X f ξ) := by
  refine (hf.process H ha ht).drift ?_
  filter_upwards with q
  simp only [expFee,allocate,expSpeed,gen,react,sub_self,mul_zero,zero_mul,Pi.zero_apply]

theorem Transit.mark_shift (hf : Transit T f (react a f))
    (H : Segment N μ X ξ T) (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ T) :
    Shift P (P.withDensity (high (currentExp X f) T)) N T 1 (laplaceRate a f ξ)
      (currentExp X f) (previousExp X f) (expJump a X f ξ) := by
  have he := hf.exp_free H ha ht
  have hn : ∀ᵐ w ∂P, ∀ s ∈ Icc (0:ℝ) T, 0 ≤ currentExp X f s w :=
    ae_of_all _ fun _ _ _ => (exp_pos _).le
  refine base_shift N (he.history ht hn) he ?_ (fun _ => ENNReal.ofReal_ne_top) hn ?_ ?_
  · exact ((shock_mark hf.meas H.predictable a).unary (f := fun x => Real.exp (-x))
      measurable_id'.neg.exp).ofReal
  · filter_upwards [prior_ae H ht] with w hw
    filter_upwards [from_time hw le_rfl a] with p hp hs
    simp only [currentExp,previousExp,hp hs]
  filter_upwards [he.points.jumps] with w hw p hs hp
  have h := hw p hs hp
  rw [laplaceRate,ENNReal.toReal_ofReal (exp_pos _).le]
  simp only [expJump,pastValue] at h
  linarith only [h]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.exp_free
#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.mark_shift

