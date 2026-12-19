import checks.AbsorbingKernel

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}

def kernelPrice (a : ℝ) := powerPrice ((1-a)/2) (Form.Z^(a-1)) 0

lemma kernel_maximum (ht : 0 < t) : (⨆ y, |K t y|) = Form.Z / √t := by
  have h : ∀ y, |K t y| ≤ Form.Z / √t := fun y => by
    rw [abs_of_pos (K_pos ht y)]
    exact K_bound ht y
  apply (ciSup_le h).antisymm
  have hh : BddAbove (Set.range (fun y => |K t y|)) :=
    ⟨_,by rintro _ ⟨y,rfl⟩; exact h y⟩
  have h₀ := le_ciSup (f := fun y => |K t y|) hh 0
  rw [abs_of_pos (K_pos ht 0),K] at h₀
  simpa using h₀

lemma kernelPrice_eq (ht : 0 < t) (a) :
    kernelPrice a t = (⨆ y, |K t y|)^(a-1) := by
  rw [kernel_maximum ht,div_rpow Form.Z_pos.le (sqrt_nonneg _),
    sqrt_eq_rpow,← rpow_mul ht.le,div_eq_mul_inv,← rpow_neg ht.le,
    show -(1/2*(a-1)) = (1-a)/2 by ring,kernelPrice,powerPrice,add_zero]

lemma unit_source_rate (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 < t) (x) :
    nonlinearRate a (pointV a 1) t x ≤ kernelPrice a t := by
  rw [kernelPrice_eq ht,kernel_maximum ht]
  have h := (unit_source_killed ha).inside
  exact rpow_le_rpow (h.nn t ht x) ((h.le t ht x).trans (K_bound ht x)) (sub_nonneg.mpr ha.1.le)

lemma kernel_cost (ha : a ∈ Ioo (1:ℝ) 2) :
    Rate (kernelPrice a) ∧
      (∫ t in (0:ℝ)..1, kernelPrice a t) = Form.Z^(a-1) / ((3-a)/2) := by
  have h := price_budget (r := (1-a)/2) (by linarith [ha.2])
    (rpow_nonneg Form.Z_pos.le (a-1)) (le_refl 0)
  refine ⟨h.rate,?_⟩
  rw [kernelPrice,h.factor.integral zero_le_one,h.start,sub_zero,powerPrimitive,abs_one,one_rpow,
    mul_one,zero_mul,add_zero,show (1-a)/2+1 = (3-a)/2 by ring]

end StableHeat.Mix

#print axioms StableHeat.Mix.kernel_maximum
#print axioms StableHeat.Mix.kernelPrice_eq
#print axioms StableHeat.Mix.unit_source_rate
#print axioms StableHeat.Mix.kernel_cost

