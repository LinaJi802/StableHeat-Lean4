import StableHeat.Weight.Deficit

/-! Translation of real set integrals and the four edges of a
characteristic rectangle. The order of the two inner corners does
not have to be fixed. -/
noncomputable section
namespace StableHeat.Balance
open Real Set Filter Topology MeasureTheory
variable {f : ℝ → ℝ} {s t x y r : ℝ}

lemma join (hst : s ≤ t) (htr : t ≤ r) (hs : IntegrableOn f (Ioc s t))
    (ht : IntegrableOn f (Ioc t r)) :
    (∫ z in Ioc s t, f z) + (∫ z in Ioc t r, f z) = ∫ z in Ioc s r, f z := by
  rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hs ht,
    Ioc_union_Ioc_eq_Ioc hst htr]

lemma translate (hst : s ≤ t) (b : ℝ) (f : ℝ → ℝ) :
    (∫ z in Ioc s t, f (z+b)) = ∫ z in Ioc (s+b) (t+b), f z := by
  rw [← intervalIntegral.integral_of_le hst,intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_of_le (by gcongr)]

lemma translate_int (hst : s ≤ t) (b : ℝ) (hi : IntegrableOn (fun z => f (z+b)) (Ioc s t)) :
    IntegrableOn f (Ioc (s+b) (t+b)) := by
  have hu := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hi).comp_add_right (-b)
  simp only [sub_neg_eq_add,neg_add_cancel_right] at hu
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by gcongr : s+b ≤ t+b)).mp hu

def west (f : ℝ → ℝ) (s t x : ℝ) := ∫ r in Ioc s t, f (r+x-s)
def north (f : ℝ → ℝ) (s t x y : ℝ) := ∫ h in Ioc x y, f (t+h-s)

lemma west_eq (hst : s ≤ t) (f x) :
    west f s t x = ∫ h in Ioc x (t+x-s), f h := by
  have he := translate hst (x-s) f
  simp only [← add_sub_assoc,add_sub_cancel_left] at he
  exact he

lemma north_eq (hxy : x ≤ y) (f s t) :
    north f s t x y = ∫ h in Ioc (t+x-s) (t+y-s), f h := by
  have he := translate hxy (t-s) f
  simp only [show ∀ h, h+(t-s)=t+h-s by intro; ring] at he
  exact he

theorem edges (hst : s ≤ t) (hxy : x ≤ y)
    (hi : IntegrableOn (fun r => f (r+x-s)) (Ioc s t))
    (hj : IntegrableOn (fun h => f (t+h-s)) (Ioc x y)) :
    IntegrableOn f (Ioc x y) ∧
    west f s t x + north f s t x y = west f s t y + ∫ h in Ioc x y, f h := by
  have h₁ : IntegrableOn f (Ioc x (t+x-s)) := by
    have hm : IntegrableOn (fun r => f (r+(x-s))) (Ioc s t) := by
      simpa only [← add_sub_assoc] using hi
    simpa only [← add_sub_assoc,add_sub_cancel_left] using translate_int hst (x-s) hm
  have h₂ : IntegrableOn f (Ioc (t+x-s) (t+y-s)) := by
    have hm : IntegrableOn (fun r => f (r+(t-s))) (Ioc x y) := by
      simpa only [show ∀ h, h+(t-s)=t+h-s by intro; ring] using hj
    simpa only [show ∀ h, h+(t-s)=t+h-s by intro; ring] using translate_int hxy (t-s) hm
  have ha : x ≤ t+x-s := by linarith
  have hb : t+x-s ≤ t+y-s := by linarith
  have hc : y ≤ t+y-s := by linarith
  have hu := h₁.union h₂
  rw [Ioc_union_Ioc_eq_Ioc ha hb] at hu
  have hv := hu.mono_set (Ioc_subset_Ioc_right hc)
  refine ⟨hv,?_⟩
  rw [west_eq hst,north_eq hxy,west_eq hst,join ha hb h₁ h₂,add_comm _ (∫ h in Ioc x y, f h),
    join hxy hc hv (hu.mono_set (Ioc_subset_Ioc_left hxy))]

end StableHeat.Balance
