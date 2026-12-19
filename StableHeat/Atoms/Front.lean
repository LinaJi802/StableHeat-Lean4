import StableHeat.Bridge.Plan
import StableHeat.WeakLp.Interval

/-! Evaluate the closed martingale of an elementary terminal integral
by restricting the same integrand to marks up to the observation time. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t r c v T L : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y Z V W : Ω → ℝ} {b : Prop} {A : Set Ω}
variable {D : Set ℝ} {p : Mark} {ν : Measure Mark} {f : Mark → ℝ}

def frontField (r : ℝ) (F : Field Ω) : Field Ω := fun w => Slab.before r (F w)

lemma Plan.front (h : Plan a ℱ T s F) (hs : 0 ≤ s) (hr : s ≤ r) :
    Plan a ℱ r s (frontField r F) := by
  induction h with
  | zero s =>
    convert (Plan.zero (ℱ := ℱ) (a := a) (t := r) s) using 1
    ext; simp [frontField,Slab.before]
  | branch B hB _ _ ih ik =>
    convert Plan.branch B hB (ih hs hr) (ik hs hr) using 1
    ext w p; by_cases he : w ∈ B <;> simp [frontField,he]
  | @cons s u F h₀ h₁ h₂ f hf hG ih =>
    rcases le_total r u with he|he
    · convert Plan.slab (ℱ := ℱ) hs hr (hf.cut r).1 using 1
      ext w p
      by_cases hp : p.1 ≤ r
      · simp [frontField,Slab.before,hp,hG.early w p (hp.trans he)]
      · simp [frontField,Slab.before,hp]
    · convert Plan.cons hs h₁ he hf (ih (hs.trans h₁) he) using 1
      ext w p
      by_cases hp : p.1 ≤ r
      · simp [frontField,Slab.before,hp]
      · simp [frontField,Slab.before,hp,hf.time p (fun h => hp (h.2.trans he))]

def prefixValue (N : Noise a P ℱ) (F : Field Ω) (r : ℝ) (w : Ω) :=
  (∫ p, Slab.before r (F w) p ∂N.N w) - ∫ p, Slab.before r (F w) p ∂intensity a

omit m [IsProbabilityMeasure P] in
lemma partition_value (ν : Measure Mark) {r : ℝ}
    (hi : Integrable (Slab.before r f) ν) (hj : Integrable (Slab.after r f) ν) :
    (∫ p, Slab.before r f p ∂ν) + (∫ p, Slab.after r f p ∂ν) = ∫ p, f p ∂ν := by
  rw [← integral_add hi hj]
  simp only [Slab.partition]

lemma Elementary.prefix_conditional (h : Elementary N b T 0 F X V)
    (hr : 0 ≤ r) (_ht : r ≤ T) : prefixValue N F r =ᵐ[P] P[X | ℱ r] := by
  obtain ⟨Y,W,hy⟩ := (h.plan.front le_rfl hr).realize N
  obtain ⟨Z,U,hz⟩ := (h.plan.tail le_rfl hr).realize N
  have he : X =ᵐ[P] fun w => Y w + Z w := by
    filter_upwards [h.ordinary,hy.ordinary,hz.ordinary] with w hx hy' hz'
    dsimp only [frontField,tailField] at hy' hz'
    rw [hx.2.2,hy'.2.2,hz'.2.2,sub_add_sub_comm,
      partition_value _ hy'.1 hz'.1,partition_value _ hy'.2.1 hz'.2.1]
  refine hy.payment_eq.symm.trans ?_
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le r) h.centered.1
    (fun _ _ _ => hy.centered.1.integrableOn) _ (hy.adapted hr).1.aestronglyMeasurable
  intro A hA _
  rw [integral_congr_ae (ae_restrict_of_ae he),integral_add hy.centered.1.integrableOn
    hz.centered.1.integrableOn,hz.centered.2 _ hA,add_zero]

end StableHeat.Poisson
