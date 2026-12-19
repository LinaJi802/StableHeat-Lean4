import checks.DerivativeUnderState

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}

def lapWith (X : Path Ω) (w : Density Ω) (t x : ℝ) (f : ℝ → ℝ) (l : ℝ) (ω : Ω) :=
  exp (-(l*w t ω x))*Z (X t ω) x f

def lapDerivative (X : Path Ω) (w : Density Ω) (t x : ℝ) (f : ℝ → ℝ) (l : ℝ) (ω : Ω) :=
  -(w t ω x * exp (-(l*w t ω x)) * Z (X t ω) x f)

omit m in
lemma laplace_diff (X : Path Ω) (w : Density Ω) (t x : ℝ) (f : ℝ → ℝ) (l : ℝ) (ω : Ω) :
    HasDerivAt (fun b => lapWith X w t x f b ω) (lapDerivative X w t x f l ω) l := by
  apply (((((hasDerivAt_id' l).mul_const (w t ω x)).neg).exp).mul_const
    (Z (X t ω) x f)).congr_deriv
  simp only [lapDerivative,Pi.neg_apply]
  ring

theorem laplace_derivative (S : Solution N μ X w) (ht : 0 ≤ t) (hf : Data f) (hL : 0 < L) (x) :
    HasDerivAt (fun b => ∫ ω, lapWith X w t x f b ω ∂P)
      (∫ ω, lapDerivative X w t x f L ω ∂P) L := by
  have hm := S.predictable.sample t x
  have hz := regular_Z S ht hf x
  have hD : Measurable (lapDerivative X w t x f L) := by unfold lapDerivative; fun_prop
  have hs := lt_mem_nhds (half_lt_self hL)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := lapWith X w t x f) (F' := lapDerivative X w t x f) hs
    (mem_of_superset hs fun b hb => (lap_int S ht hf
      ((half_pos hL).le.trans (show L/2 < b from hb).le) x).aestronglyMeasurable)
    (lap_int S ht hf hL.le x) hD.aestronglyMeasurable
    (ae_of_all _ fun ω b hb => laplace_bd hL hb (S.nonneg _ ω _) (Z_bd _ _ hf))
    (integrable_const (2/L)) (ae_of_all _ fun ω b _ => laplace_diff X w t x f b ω)).2

end StableHeat.Mix

#print axioms StableHeat.Mix.laplace_diff
#print axioms StableHeat.Mix.laplace_derivative

