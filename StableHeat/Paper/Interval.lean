import StableHeat.Paper.Algebra

/-! Restriction to an interval where the integrand is supported. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology Function Joint
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r ε : ℝ} {F G H : Field Ω} {b : Prop} {N : Noise a P ℱ}
  {X Y V W : Ω → ℝ} {Z U : ℕ → Ω → ℝ} {D E : ℕ → Field Ω}


def tailField (r : ℝ) (F : Field Ω) : Field Ω := fun w => Slab.after r (F w)

lemma Plan.tail (h : Plan a ℱ t s F) (hs : 0 ≤ s) (hr : s ≤ r) :
    Plan a ℱ t r (tailField r F) := by
  induction h with
  | zero =>
    convert (Plan.zero (ℱ := ℱ) (a := a) (t := t) r) using 1
    ext; simp [tailField,Slab.after]
  | branch B hB _ _ ih ik =>
    convert Plan.branch B (ℱ.mono hr _ hB) (ih hs hr) (ik hs hr) using 1
    ext w p; by_cases he : w ∈ B <;> simp [tailField,he]
  | @cons s v F h₀ h₁ h₂ f hf hG ih =>
    rcases le_total r v with he|he
    · convert Plan.cons (hs.trans hr) he h₂ (hf.cut r).2 hG using 1
      ext w p
      by_cases hp : p.1 ≤ r
      · simp [tailField,Slab.after,hp,hG.early w p (hp.trans he)]
      · simp [tailField,Slab.after,hp]
    · convert ih (hs.trans h₁) he using 1
      ext w p
      by_cases hp : p.1 ≤ r
      · simp [tailField,Slab.after,hp]
      · simp [tailField,Slab.after,hp,hf.time p (fun h => hp (h.2.trans he))]

lemma charge_tail (h : FiniteAction P a F) (k : FiniteAction P a G)
    (hl : FiniteAction P a (tailField r F)) (hu : ∀ w p, p.1 ≤ r → G w p = 0) :
    ∀ᵐ w ∂P, charge a (tailField r F) G w ≤ charge a F G w := by
  filter_upwards [(h.diff k).finite,(hl.diff k).finite] with w hi hj
  apply integral_mono hj hi
  intro p
  by_cases hp : p.1 ≤ r
  · simpa only [tailField,Slab.after,ite_eq_left hp,hu w p hp,sub_zero,toll,abs_zero,κ_zero]
      using toll_nn (F w p)
  · simp [tailField,Slab.after,hp]

variable [IsProbabilityMeasure P]

lemma LocalIntegral.tail (h : LocalIntegral N s t F X) (hs : 0 ≤ s) (hr : s ≤ r) (ht : r ≤ t)
    (hu : ∀ w p, p.1 ≤ r → F w p = 0) : LocalIntegral N r t F X := by
  obtain ⟨D,Z,U,hz,hc,hx⟩ := h.approx
  choose Y V hy using fun n => ((hz n).plan.tail hs hr).realize N
  have hd : ∀ᵐ w ∂P, Tendsto (fun n => charge a (tailField r (D n)) F w) atTop (𝓝 0) := by
    filter_upwards [hc,ae_all_iff.mpr fun n => charge_tail (hz n).finiteAction h.field
      (hy n).finiteAction hu] with w hi hj
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi (fun _ =>
      charge_nn _ _ _ _) hj
  obtain ⟨k,hk,he⟩ := Elementary.close hz (fun n => (hy n).earlier hs hr ht) (hr.trans ht)
    hc hd h.field hx
  exact ⟨h.field,_,_,_,fun n => hy (k n),hd.mono fun _ hw => hw.comp hk,he⟩

end StableHeat.Poisson

