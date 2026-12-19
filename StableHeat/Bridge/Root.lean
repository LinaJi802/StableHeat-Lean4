import Mathlib.Analysis.MeanInequalitiesPow
import StableHeat.Bridge.Pay

/-! Sharp mark bounds for perturbation of the density and subtraction of the cutoff. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}

variable {G H : Poisson.Field Space} {Y : ℕ → Poisson.Field World}

open SPDE.Dynkin
variable {x y z b : ℝ} {U V : ℝ × ℝ → ℝ}


lemma root_gap (ha : 1 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |root a x-root a y|^a ≤ |x-y| := by
  have ha' := zero_lt_one.trans ha
  suffices h : |root a x-root a y| ≤ root a |x-y| from
    (rpow_le_rpow (abs_nonneg _) h ha'.le).trans_eq (root_pow ha' (abs_nonneg _))
  have he {x y} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      root a x-root a y ≤ root a |x-y| := by
    have hs : x ≤ |x-y| + y := sub_le_iff_le_add.mp (le_abs_self _)
    refine sub_le_iff_le_add.mpr ((rpow_le_rpow hx hs (one_div_nonneg.mpr ha'.le)).trans ?_)
    exact rpow_add_le_add_rpow (abs_nonneg _) hy (one_div_nonneg.mpr ha'.le)
      ((div_le_iff₀ ha').mpr (by linarith))
  exact abs_sub_le_iff.mpr ⟨he hx hy,by rw [abs_sub_comm x]; exact he hy hx⟩

lemma toll_linear (ha : a ∈ Ioo (1:ℝ) 2) (b : ℝ) :
    Budget (nu a) (fun z => toll (b*z)) (|b|^a) := by
  have hu : (∫ z, toll (b*z) ∂nu a) = |b|^a := by
    rw [← Levy.laplace ha (abs_nonneg b)]
    refine integral_congr_ae ((Levy.ae_pos a).mono fun z hz => ?_)
    simp only [toll,κ,abs_mul,abs_of_nonneg hz.le]
  refine ⟨ae_of_all _ fun _ => toll_nn _,?_,hu.le⟩
  by_cases hb : b = 0
  · simp [hb,toll]
  exact Integrable.of_integral_ne_zero (hu.trans_ne (rpow_pos_of_pos (abs_pos.mpr hb) a).ne')

lemma toll_roots (ha : a ∈ Ioo (1:ℝ) 2) (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : |b| ≤ C) :
    Budget (nu a) (fun z => toll (b*root a x*z - b*root a y*z)) (C^a * |x-y|) := by
  simp only [← sub_mul,← mul_sub]
  refine (toll_linear ha _).bigger ?_
  rw [abs_mul,mul_rpow (abs_nonneg _) (abs_nonneg _)]
  exact mul_le_mul (rpow_le_rpow (abs_nonneg _) hb (zero_lt_one.trans ha.1).le)
    (root_gap ha.1 hx hy) (rpow_nonneg (abs_nonneg _) _) (rpow_nonneg ((abs_nonneg _).trans hb) _)

lemma toll_square {d : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hx : 0 ≤ x)
    (hb : |b| ≤ C) :
    Budget (nu a) (fun z => toll (Cut.J a d x z*b - b*root a x*z)) (C^2*Cut.err a d*x) := by
  have hm : Measurable (fun z => (root a x*z-Cut.J a d x z)^2) := by unfold Cut.J; fun_prop
  have hi := Budget.of_cap hm (ae_of_all (nu a) fun _ => sq_nonneg _)
    (mul_nonneg hx (Cut.err_pos ha hd).le) (Cut.square_error ha hd hx).le
  rw [mul_assoc,mul_comm (Cut.err _ _) x]
  refine (hi.scale (sq_nonneg C)).mono (toll_cont.measurable.comp (by unfold Cut.J; fun_prop))
    (ae_of_all _ fun _ => toll_nn _) (ae_of_all _ fun z => ?_)
  refine ((Jet.κ_cost (abs_nonneg _)).trans (Jet.cost_sq (abs_nonneg _))).trans ?_
  rw [sq_abs]
  calc
    _ = |b|^2*(root a x*z-Cut.J a d x z)^2 := by rw [sq_abs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb 2) (sq_nonneg _)

end StableHeat.Joint

