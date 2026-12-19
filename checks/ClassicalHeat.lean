import StableHeat.Regularity.Absorption
import checks.TimeDerivative
import checks.Quotient

/-! Pointwise, classical form of (2.16). For bounded Borel
initial data, restart at half of the observation time. In this way all
differentiability is derived from the mild equation. -/
noncomputable section
namespace StableHeat.Smoothing
open Real Set Filter MeasureTheory Topology Heat
open Form (m)
variable {a b T s t r x C B : ℝ} {f g : ℝ → ℝ} {u F G : SpaceTime}


open SPDE (lap quotient perturbed quotientSource)

lemma Pointwise.divide_sub {v G : SpaceTime} (h : Pointwise u F) (k : Pointwise v G) (c : ℝ) :
    Pointwise (fun t x => (u t x - v t x)/c) (fun t x => (F t x - G t x)/c) := by
  have he (t) (ht : 0 < t) :
      deriv (fun x => (u t x - v t x)/c) =
        fun x => (deriv (u t) x - deriv (v t) x)/c :=
    funext fun x => ((((h.dx t ht x).hasDerivAt).sub (k.dx t ht x).hasDerivAt).div_const c).deriv
  refine ⟨fun t ht x => ((h.cont t ht x).sub (k.cont t ht x)).div_const c,
    fun t ht x => ((h.dx t ht x).sub (k.dx t ht x)).div_const c,?_,?_⟩
  · intro t ht x
    rw [he t ht]
    exact ((h.dxx t ht x).sub (k.dxx t ht x)).div_const c
  intro t ht x
  have he' := (((h.dxx t ht x).hasDerivAt.sub (k.dxx t ht x).hasDerivAt).div_const c).deriv
  apply (((h.dt t ht x).sub (k.dt t ht x)).div_const c).congr_deriv
  unfold lap
  simp only [Pi.sub_apply] at he'
  rw [he t ht,he']
  ring

/-- Equation (2.16), using the actual time and second space derivatives. -/
theorem quotient_classical (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    {ε : ℝ} (he : 0 < ε) :
    Pointwise (quotient a ε f g) (quotientSource a ε f g) ∧
    ∀ t > 0, ∀ z,
      let Z := quotient a ε f g
      deriv (fun r => Z r z) t - 1/2 * deriv (deriv (Z t)) z =
        -(functionV a (perturbed f g ε) t z ^ a - functionV a f t z ^ a)/ε ∧
      deriv (fun r => Z r z) t - 1/2 * deriv (deriv (Z t)) z ≤
        -a * functionV a f t z ^ (a-1) * Z t z := by
  have hk : Data (perturbed f g ε) := hf.add (hg.scale he.le)
  have h₀ := (absorption hk ha).2.divide_sub (absorption hf ha).2 ε
  have hh : Pointwise (quotient a ε f g) (quotientSource a ε f g) := by
    unfold quotient quotientSource
    simpa only [reaction,neg_sub_neg,neg_sub] using! h₀
  refine ⟨hh,fun t ht z => ?_⟩
  dsimp only
  rw [(hh.dt t ht z).deriv,← lap,add_sub_cancel_left]
  exact ⟨rfl,(SPDE.quotient_trajectory ha hf hg he).2 t z⟩

/-- The comparison with the point-source killing rate, in the
classical subsolution formulation used in Lemma 2.4. -/
theorem quotient_killed (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    {ε L η : ℝ} (he : 0 < ε) (hL : 0 ≤ L) (hη : 0 < η) (y : ℝ)
    (hi : ∀ z, L * SPDE.heatTest η y z ≤ f z) (hs : 0 < s) :
    let Z := quotient a ε f g
    (∀ t x, 0 ≤ Z t x) ∧
    (∀ T ≥ s, ∃ B ≥ 0, ∀ t ∈ Icc s T, ∀ x, |Z t x| ≤ B) ∧
    ∃ e : ClassicalHeat s Z, ∀ t > s, ∀ z,
      e.residual t z ≤ -(a * pointV a L (t+η) (z-y) ^ (a-1) * Z t z) := by
  have hq := (quotient_classical ha hf hg he).1
  have hk : Data (perturbed f g ε) := hf.add (hg.scale he.le)
  refine ⟨fun t x => (SPDE.quotient_bounds ha hf hg he t x).1,fun T ht =>
    (SPDE.quotient_trajectory ha hf hg he).1.bound s T hs ht,hq.classical hs,?_⟩
  intro t ht z
  have hd := SPDE.delta_killing ha hf hk (SPDE.perturbed_order hg he f) hL hη hi
    (hs.trans ht) z
  have hh := div_le_div_of_nonneg_right hd he.le
  rw [hq.residual hs]
  simpa only [SPDE.deltaSource,reaction,SPDE.delta,Linear.kill,quotient,quotientSource,
    neg_sub_neg,neg_sub,neg_div,mul_div_assoc] using! hh

end StableHeat.Smoothing
#print axioms StableHeat.Smoothing.absorption
#print axioms StableHeat.Smoothing.quotient_classical

#print axioms StableHeat.Smoothing.quotient_killed
