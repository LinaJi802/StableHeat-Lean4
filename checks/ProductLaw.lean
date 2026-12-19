import checks.ProductBounds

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
variable {U U₀ M M₀ : Track Ω} {E : Fee Ω}

def productMark (X₀ Y₀ : Track Ω) (J K : Fee Ω) (q : Ω × Mark) :=
  pastValue Y₀ q * J q + pastValue X₀ q * K q + J q * K q

def productFee (ρ : Ω × Mark → ℝ≥0∞) (X₀ Y₀ : Track Ω) (D J E K : Fee Ω)
    (q : Ω × Mark) :=
  pastValue Y₀ q * D q + pastValue X₀ q * E q + (ρ q).toReal * (J q * K q)

lemma Changes.mul (hx : Changes Q N T X X₀ J) (hy : Changes Q N T Y Y₀ K)
    (hx' : Earlier ℱ X₀) (hy' : Earlier ℱ Y₀) :
    Changes Q N T (timesTrack X Y) (timesTrack X₀ Y₀) (productMark X₀ Y₀ J K) := by
  have he : productMark X₀ Y₀ J K = shift₂ (fun x y => x*y) X₀ Y₀ J K := by
    funext q
    unfold productMark shift₂
    ring
  rw [he]
  exact hx.pair hy hx' hy' (measurable_fst.mul measurable_snd)

theorem Process.mul [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (hx : Process Q N T ρ X X₀ D J) (hy : Process Q N T ρ Y Y₀ E K) (C₀ : Balance N Q T ρ) :
    Process Q N T ρ (timesTrack X Y) (timesTrack X₀ Y₀) (productFee ρ X₀ Y₀ D J E K)
      (productMark X₀ Y₀ J K) := by
  obtain ⟨B,hb⟩ := mixed_control hx.trace hy.trace
  have h₁ := hx.trace.mul hy.trace
  have h₂ := hx.points.mul hy.points hx.trace.past hy.trace.past
  apply (chain_rule C₀ hx hy h₁ h₂ hy.trace hx.trace (mixed_err Q T X Y) hb).drift
  refine ae_of_all _ fun q => ?_
  unfold derived productFee impulse diffMark productMark
  ring

theorem Process.cross [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (hx : Process Q N T ρ X X₀ D J) (hy : Process Q N T ρ Y Y₀ E K) (C₀ : Balance N Q T ρ) :
    Integrable (fun q => (ρ q).toReal * (J q * K q)) (roll Q a 0 T) := by
  have hh := (hx.mul hy C₀).mean.int
  have hu := (hy.trace.carry le_rfl le_rfl hx.mean.int).add
    (hx.trace.carry le_rfl le_rfl hy.mean.int)
  refine (hh.sub hu).congr (ae_of_all _ fun q => ?_)
  simp only [Pi.sub_apply,Pi.add_apply,productFee,add_sub_cancel_left]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Process.mul
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.cross

