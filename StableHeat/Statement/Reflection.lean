import StableHeat.Statement.Heat

/-! The point-source solution is even, by uniqueness for the
integral equation. -/
noncomputable section
namespace StableHeat.Statement
open Real Set MeasureTheory Function
variable {a L t : ℝ} {v : ℝ → ℝ → ℝ}

theorem kernel_even (t : ℝ) : Function.Even (kernel t) := by
  intro x
  simp only [kernel_eq,Heat.K_even t x]

lemma reflected_integral (a r x : ℝ) (f : ℝ → ℝ) :
    (∫ y, kernel r (-x-y) * f y ^ a) = ∫ y, kernel r (x-y) * f (-y) ^ a := by
  refine (integral_neg_eq_self (fun y => kernel r (-x-y)*f y^a) volume).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ (fun y => ?_))
  dsimp only
  rw [show -x - -y = -(x-y) by ring,kernel_even r (x-y)]

theorem PointSource.reflect (hv : PointSource a L v) :
    PointSource a L (fun t x => v t (-x)) := by
  have h : Measurable (fun p : ℝ × ℝ => (p.1,-p.2)) := by fun_prop
  refine ⟨hv.1.comp h,fun t ht x => hv.2.1 _ ht _,?_⟩
  intro t ht x
  dsimp only
  rw [hv.2.2 t ht (-x),kernel_even t x]
  exact congrArg (L * kernel t x - ·) (setIntegral_congr_fun measurableSet_Ioo
    (fun s _ => reflected_integral a (t-s) x (v s)))
  
theorem PointSource.even (hv : PointSource a L v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (ht : 0 < t) :
    Function.Even (v t) := fun x => congrFun (hv.reflect.unique hv ha hL ht) x

theorem pointV_even (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (ht : 0 < t) :
    Function.Even (Heat.pointV a L t) :=
  (pointSource_iff.mpr (Heat.point_mild ha hL)).even ha hL ht

end StableHeat.Statement
