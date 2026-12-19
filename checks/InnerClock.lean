import checks.HorizonReciprocal
import checks.TimeChangedMartingale
import checks.ClockIntensity
import checks.SpanRate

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

def innerClock (ℱ : Filtration ℝ m) (hh : 0 < h) (ht : 0 ≤ t) (u : ℝ) :
    Filtration (Icc (0:ℝ) u) m where
  seq i := ℱ (age h t i.val)
  mono' _ _ hij := ℱ.mono ((age_monotone hh ht).monotone hij)
  le' _ := ℱ.le _

lemma inside_clock (hh : 0 < h) (ht : 0 ≤ t) (u : ℝ) {F : ℝ → Ω → ℝ}
    (H : Martingale (fun i : Icc (0:ℝ) (age h t u) => F i.val)
      (Horizon.during ℱ (age h t u)) Q) :
    Martingale (fun i : Icc (0:ℝ) u => F (age h t i.val)) (innerClock ℱ hh ht u) Q := by
  have hh' := (age_monotone hh ht).monotone
  let atTime (i : Icc (0:ℝ) u) : Icc (0:ℝ) (age h t u) :=
    ⟨age h t i.val,by simpa only [(span_endpoints hh ht).2.1] using hh' i.property.1,
      hh' i.property.2⟩
  exact ⟨fun i => H.1 (atTime i),fun {i j} hij =>
    H.condExp_ae_eq (i := atTime i) (j := atTime j) (hh' hij)⟩

lemma inside_time (hh : 0 < h) (ht : 0 ≤ t) (u : ℝ) :
    let s := age h t u
    let r := t+h-s
    spanTime r s = u ∧ age r s = age h t ∧ s+r = t+h := by
  have hm := add_pos_of_nonneg_of_pos ht hh
  dsimp only
  have he : age h t u + (t+h-age h t u) = t+h := by ring
  refine ⟨?_,funext fun v => ?_,he⟩
  · rw [spanTime,he,age,sub_sub_cancel,← div_div,div_self hm.ne',one_div,exp_neg,
      inv_inv,log_exp]
  simp only [age,sub_sub_cancel,sub_add_cancel]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.innerClock
#print axioms StableHeat.Growth.Sampling.Quadratic.inside_clock
#print axioms StableHeat.Growth.Sampling.Quadratic.inside_time

