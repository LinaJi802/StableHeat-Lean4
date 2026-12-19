import checks.BackgroundWeight

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The second displayed bound after (4.13), with constants α(α−1)
and 4 in place of the undetermined common constant. -/
variable {φ : ℝ → ℝ}

def oldSquare (a b D r x : ℝ) (f g φ : ℝ → ℝ) (q : ℝ × ℝ) :=
  field a (infiniteTest a r x) f g (tilt b D) q * (bg a (zoom a r x φ) g q.1 * q.2)^2

lemma old_square_eq (ha : a ∈ Ioo (1:ℝ) 2) (b D r x f g φ) :
    oldSquare a b D r x f g φ =
      scaledField a (infiniteTest a r x) f g (sqRelative a r x φ) (oldKernel b D) := by
  funext q
  dsimp only [oldSquare,field,bg,base,scaledField,sqRelative,oldKernel]
  rw [← rel_eq ha]
  ring

theorem old_moment (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (hD : 0 < D) (hφ : Measurable φ) (hi : Data (sqTest a φ)) (x) :
    Integrable (oldSquare a b D r x f g φ) (marks a) ∧
    r * (∫ q, oldSquare a b D r x f g φ q ∂marks a) ≤
      a*(a-1)*bar a r x g (sqTest a φ) + 4*(spread (zoom a r x (sqTest a φ)) f g / D) := by
  rw [old_square_eq ha]
  have hv := infinite_data ha hr x
  have hA : Measurable (sqRelative a r x φ) := (rel_meas ha hφ r x).pow_const 2
  have hn (y) : 0 ≤ sqRelative a r x φ y := sq_nonneg _
  have hm : Measurable (field a (infiniteTest a r x) f g (oldKernel b D)) := by
    refine mark_field S hv a ?_
    unfold oldKernel tilt boost; fun_prop
  obtain ⟨hk,he⟩ := sq_major_int S ha hr hi x D
  have hh := old_sites S ha hb hv hD
  have hl := weighted_int hm hA hn hk hh
  refine ⟨hl,(weighted_eq hl r).le.trans (le_trans ?_ he.le)⟩
  exact mul_le_mul_of_nonneg_left (integral_mono_ae (weighted_integral hl) hk
    (hh.mono fun y hy => mul_le_mul_of_nonneg_left hy.2.2 (hn y))) hr.le

theorem guard_moment (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9)
    (hb : b ∈ Icc (0:ℝ) 1) (hr : 0 < r) (hD : 0 < D) (hc : 0 ≤ C) (x) :
    let φ := guardTest a C
    Integrable (oldSquare a b D r x f g φ) (marks a) ∧
    r * (∫ q, oldSquare a b D r x f g φ q ∂marks a) ≤
      a*(a-1)*bar a r x g (sqTest a φ) + 4*(spread (zoom a r x (sqTest a φ)) f g / D) :=
  old_moment S ha hb hr hD (guard_data ha hc).meas (guard_square ha hp hc) x

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.old_square_eq
#print axioms StableHeat.Growth.Sampling.old_moment
#print axioms StableHeat.Growth.Sampling.guard_moment

