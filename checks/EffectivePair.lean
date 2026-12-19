import checks.EffectiveBand

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

open SPDE.Dynkin (root root_nonneg)

lemma credit_range (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v)
    (hh : pulse a (grid j)*v ∈ Icc H.c₁ H.c₂) (hz : z ∈ fullBand a j) :
    Manuscript.Marks.credit a j v z ∈ Icc (lowerJump a H*weight a j) (major a H*weight a j) := by
  have hp := zero_lt_one.trans ha.1
  obtain ⟨h₁,h₂,h₃⟩ := sizes hp hz
  have hn := root_nonneg a hv
  have hs := (root_range (H := H) ha hv hh).1
  rw [Manuscript.Marks.credit,Manuscript.Marks.hi_eq hp,Manuscript.Marks.lo_eq hp]
  change root a v * _ ∈ _
  constructor
  · rw [lowerJump,mul_comm _ (fullGap a),mul_assoc]
    apply (mul_le_mul_of_nonneg_left hs (fullGap_pos hp).le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h₃ hn
  have ht : radius a j ≤ high a j z := h₁.trans
    (sub_nonneg.mp ((mul_pos (fullGap_pos hp) (radius_pos ..)).le.trans h₃))
  apply (mul_le_mul_of_nonneg_left (sub_le_self _ ((radius_pos ..).le.trans h₁)) hn).trans
  exact (whole_band (H := H) ha hv hh ⟨ht,h₂⟩).2

/-- Both jumps are strictly effective, with a uniform positive margin.
The two subtractions of d therefore cancel exactly at the level of states. -/
theorem effective_pair (ha : a ∈ Ioo (1:ℝ) 2) (H : Bounds) :
    ∀ᶠ j in atTop, ∀ {v z d}, 0 ≤ v → pulse a (grid j)*v ∈ Icc H.c₁ H.c₂ →
      z ∈ fullBand a j → d ∈ Ioc 0 (weight a j / j) →
      let l := Cut.J a d v (low a j z)
      let h := Cut.J a d v (high a j z)
      let m := Manuscript.Marks.credit a j v z
      0 < l ∧ 0 < h ∧ h - l = m ∧
      m ∈ Icc (lowerJump a H * weight a j) (major a H * weight a j) ∧
      ∀ μ x, Cut.place μ x h = Cut.place (Cut.place μ x l) x m := by
  have hp := zero_lt_one.trans ha.1
  filter_upwards [effective_band ha H] with j he v z d hv hh hz hd
  obtain ⟨h₁,h₂,h₃⟩ := sizes hp hz
  have h₄ := sub_nonneg.mp ((mul_pos (fullGap_pos hp) (radius_pos ..)).le.trans h₃)
  obtain ⟨el,hl,_⟩ := he hv hh ⟨h₁,h₄.trans h₂⟩ hd
  obtain ⟨eh,hh',_⟩ := he hv hh ⟨h₁.trans h₄,h₂⟩ hd
  have h₀ := mul_pos (div_pos (small_pos a H) two_pos) (weight_pos a j)
  have hc := credit_range (H := H) ha hv hh hz
  have hm := (mul_pos (lowerJump_pos hp H) (weight_pos a j)).trans_le hc.1
  have heq : Cut.J a d v (high a j z) - Cut.J a d v (low a j z) = Manuscript.Marks.credit a j v z := by
    rw [eh,el,Manuscript.Marks.credit,Manuscript.Marks.hi_eq hp,Manuscript.Marks.lo_eq hp]
    change _ = root a v * _
    ring
  refine ⟨h₀.trans_le hl,h₀.trans_le hh',heq,hc,fun μ x => ?_⟩
  rw [Cut.place_twice μ x (h₀.le.trans hl) hm.le,← heq,add_sub_cancel]

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.credit_range
#print axioms StableHeat.Selection.Randomized.effective_pair

