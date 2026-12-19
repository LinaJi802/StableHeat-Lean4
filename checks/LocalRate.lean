import checks.ExponentialRate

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

include hf H ha ht in
theorem Transit.localized :
    Process P N T 1 (currentExp X f) (previousExp X f) (expRate a X f d ξ)
      (expJump a X f ξ) := by
  have hx := hf.trace H ha
  obtain ⟨hk,he⟩ := hf.cost H ha ht
  have hd := allocate_int ha (hf.source_int H ha ht).2
  refine Process.from_rates ht hx (hf.changes H ha ht) (hf.speed H ha ht) (hf.square H ha ht)
    (hx.carry le_rfl le_rfl (hk.sub hd)) ?_ (hf.energy H ha ht)
  filter_upwards [(pace_fubini hk).1,(pace_fubini hd).1,he] with q hc hv hh
  have hp := congrFun (pace_allocate ha (prev X d)) q
  change (∫ y, previousExp X f q.2 q.1 *
    (panel (levyCost a f ξ) q y - panel (allocate (prev X d)) q y) ∂marks a) = _
  rw [integral_const_mul,integral_sub hc hv]
  change previousExp X f q.2 q.1 *
    (pace a (levyCost a f ξ) q - pace a (allocate (prev X d)) q) = _
  rw [hh,hp]
  rfl

include H ht in
lemma pre_off :
    ∀ᵐ w ∂P, ∀ s ∈ Ioc (0:ℝ) T, (∀ p : Mark, p.1 = s → N.N w {p} = 0) →
      X s w = preState X (s,w) := by
  filter_upwards [H.cadlag,segment_off_atoms H ht] with w hw h₁ s hs h₂
  rw [pre_eq hw hs.1,h₁ _ hs h₂]

def priorCost (a : ℝ) (X : Path Ω) (f d : Surface) (ξ : Density Ω) (q : Ω × Mark) :=
  -pastValue (previousExp X f) q * linOffset a X f d ξ q

omit m in
lemma rate_offset (r : Ω × Mark → ℝ≥0∞) (a : ℝ) (X : Path Ω) (f d : Surface)
    (ξ : Density Ω) (q : Ω × Mark) :
    revised 1 r (expRate a X f d ξ) (expJump a X f ξ) q -
      impulse r (expJump a X f ξ) q = priorCost a X f d ξ q := by
  simp only [revised,impulse,expRate,levyCost,κ,expJump,linOffset,priorCost,Pi.one_apply,
    ENNReal.toReal_one]
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Transit.localized
#print axioms StableHeat.Growth.Sampling.Quadratic.pre_off
#print axioms StableHeat.Growth.Sampling.Quadratic.rate_offset

