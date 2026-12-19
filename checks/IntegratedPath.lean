import checks.ConstructedTilt

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

/-- Integrate a rate in physical time, starting from zero. -/
def built (R : Ω × ℝ → ℝ) : Track Ω := fun t w => ∫ s in Ioc (0:ℝ) t, R (w,s)

lemma earlier_min (ℱ : Filtration ℝ m) :
    @Measurable ((ℝ × Ω) × ℝ) (ℝ × Ω) ((pred ℱ).prod inferInstance) (pred ℱ)
      (fun p => (min p.1.1 p.2,p.1.2)) := by
  let _ := pred ℱ
  refine measurable_generateFrom ?_
  rintro _ ⟨r,A,hA,rfl⟩
  have hi := MeasurableSpace.measurableSet_generateFrom
    (show Ioi r ×ˢ A ∈ {B | ∃ (s : ℝ) (U : Set Ω), MeasurableSet[ℱ s] U ∧
      B = Ioi s ×ˢ U} from ⟨r,A,hA,rfl⟩)
  rw [show (fun p : (ℝ × Ω) × ℝ => (min p.1.1 p.2,p.1.2)) ⁻¹' (Ioi r ×ˢ A) =
      (Ioi r ×ˢ A) ×ˢ Ioi r by ext; simp only [mem_preimage,mem_prod,mem_Ioi,lt_min_iff]; tauto]
  exact hi.prod measurableSet_Ioi

lemma earlier_built (h : Measurable[pred ℱ] (fun q : ℝ × Ω => R (q.2,q.1))) :
    Earlier ℱ (built R) := by
  let _ := pred ℱ
  unfold Earlier
  have hm := measurable_interval (F := fun q : ℝ × Ω => fun s => R (q.2,min q.1 s))
    (h.comp (earlier_min ℱ)) (measurable_const (a := (0:ℝ))) (past_time ℱ)
  convert hm using 1
  funext q
  unfold built
  refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
  rw [min_eq_right hs.2]

lemma Earlier.read (h : Earlier ℱ X) (t : ℝ) : Measurable[ℱ t] (X t) := by
  apply (h.past_sample t).mono _ le_rfl
  apply MeasurableSpace.generateFrom_le
  rintro A ⟨s,hs,hA⟩
  exact ℱ.mono hs.le A hA

lemma earlier_pace (h : MarkReal ℱ D) (a : ℝ) :
    Measurable[pred ℱ] (fun q : ℝ × Ω => pace a D (q.2,q.1)) := by
  let _ := pred ℱ
  unfold MarkReal at h
  exact (h.stronglyMeasurable.integral_prod_right' (ν := marks a)).measurable

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.earlier_min
#print axioms StableHeat.Growth.Sampling.Quadratic.earlier_built
#print axioms StableHeat.Growth.Sampling.Quadratic.Earlier.read
#print axioms StableHeat.Growth.Sampling.Quadratic.earlier_pace

