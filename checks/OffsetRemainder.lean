import checks.FixedTestBalance
import checks.RegularizationRate

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open Manuscript.Details
variable {b d x : ℝ}

lemma sublinear_sum (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 ≤ b) : b^(2-a) ≤ 1+b := by
  rcases le_total b 1 with h|h
  · exact (rpow_le_one hb h (sub_nonneg.mpr ha.2.le)).trans (le_add_of_nonneg_right hb)
  exact (rpow_le_rpow_of_exponent_le h (show 2-a ≤ (1:ℝ) by linarith [ha.1])).trans
    ((rpow_one _).le.trans (le_add_of_nonneg_left zero_le_one))

lemma chargeAt_bound (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g)
    (x : ℝ) (he : 0 ≤ ε) :
    ∀ᵐ z ∂Geometric.spatial a, |chargeAt q ε a h x f g z| ≤ 5*toll q a h x f g z := by
  have hn := A_nn hh hf.nn hg.nn x
  filter_upwards [no_impact (zero_lt_one.trans ha.1) hh hf hg x,
    Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with p hp hz
  have hw : |minus a h x f g p.1*p.2| ≤ plus a h x f g p.1*p.2 := by
    rw [abs_mul,abs_of_pos hz]
    exact mul_le_mul_of_nonneg_right (abs_minus a hh hf hg x p.1) hz.le
  rcases hn.eq_or_lt with h₀|hu
  · have h₁ := hp h₀.symm
    rw [h₁,abs_nonpos_iff] at hw
    simp [chargeAt,Tune.localRem,h₁,hw,toll,cost]
  exact q.rem_cost_hessian (D h x f g) (add_nonneg hu.le he) (q.σ_pos hu)
    (q.σ_mono hu.le (le_add_of_nonneg_right he)) hw

def fixedPart (a : ℝ) := q.L^(a-1)
def linearPart (a : ℝ) := q.δ^(1-a)+q.L^(a-1)

lemma fixedPart_pos (a) : 0 < fixedPart q a := rpow_pos_of_pos q.L_pos _
lemma linearPart_pos (a) : 0 < linearPart q a :=
  add_pos (rpow_pos_of_pos q.dp _) (fixedPart_pos q a)

theorem jumpAt_bound (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h)
    (hf : Slice f) (hg : Slice g) (x) (he : 0 ≤ ε) :
    |jumpAt q ε a h x f g| ≤
      320*Both.cap a*heatPow a h * (fixedPart q a + linearPart q a * A h x f g) := by
  obtain ⟨hi,hm⟩ := regularized_rate q ha hh hf hg x
  have hu := norm_integral_le_of_norm_le (f := chargeAt q ε a h x f g) hi.int (chargeAt_bound q ha hh hf hg x he)
  apply (hu.trans (hi.le.trans hm)).trans
  have hp := Both.cap_pos a
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hn := A_nn hh hf.nn hg.nn x
  have hv := mul_le_mul_of_nonneg_left (sublinear_sum ha hn) (fixedPart_pos q a).le
  unfold linearPart fixedPart at *
  linarith only [hv]

end StableHeat.Physical

#print axioms StableHeat.Physical.sublinear_sum
#print axioms StableHeat.Physical.chargeAt_bound
#print axioms StableHeat.Physical.fixedPart_pos
#print axioms StableHeat.Physical.linearPart_pos
#print axioms StableHeat.Physical.jumpAt_bound

