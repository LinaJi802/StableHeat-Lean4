import checks.AtomicLower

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

def ticks (a s t : ℝ) := (volume.restrict (Ioc s t)).prod (marks a)
instance (a s t) : SigmaFinite (ticks a s t) := by unfold ticks; infer_instance

def roll (Q : Measure Ω) (a s t : ℝ) := Q.prod (ticks a s t)

lemma ticks_eq (hs : 0 ≤ s) (ht : t ≤ T) (a) :
    ticks a s t = ((intensity a).restrict (markSpan 0 T)).restrict (markSpan s t) := by
  have he : markSpan s t = (Ioc s t) ×ˢ (univ : Set (ℝ × ℝ)) := by ext; simp [markSpan]
  rw [restrict_intensity,he,← Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc hs ht)]
  rfl

lemma roll_time (Q : Measure Ω) (a s t) :
    ∀ᵐ q ∂roll Q a s t, q.2.1 ∈ Ioc s t :=
  Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))

lemma roll_event {U : Ω → Prop} (h : ∀ᵐ w ∂Q, U w) (a s t) :
    ∀ᵐ q ∂roll Q a s t, U q.1 := Measure.quasiMeasurePreserving_fst.ae h

lemma roll_restrict (Q : Measure Ω) [SFinite Q] (a s t : ℝ) (h1 : u ≤ s) (h2 : t ≤ v) :
    roll Q a s t = (roll Q a u v).restrict {q | q.2.1 ∈ Ioc s t} := by
  have hh : ticks a s t = (ticks a u v).restrict (markSpan s t) := by
    have he : markSpan s t = (Ioc s t) ×ˢ (univ : Set (ℝ × ℝ)) := by ext; simp [markSpan]
    rw [ticks,ticks,he,← Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict
      measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc h1 h2)]
  have he := Measure.prod_restrict (μ := Q) (ν := ticks a u v) univ (markSpan s t)
  rw [Measure.restrict_univ] at he
  rw [roll,roll,hh,he]
  congr 1
  ext; simp [markSpan]

lemma roll_le (Q : Measure Ω) [SFinite Q] (a) (h1 : u ≤ s) (h2 : t ≤ v) :
    roll Q a s t ≤ roll Q a u v := by
  rw [roll_restrict Q a s t h1 h2]
  exact Measure.restrict_le_self

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.ticks_eq
#print axioms StableHeat.Growth.Sampling.Quadratic.roll_time
#print axioms StableHeat.Growth.Sampling.Quadratic.roll_event
#print axioms StableHeat.Growth.Sampling.Quadratic.roll_restrict

