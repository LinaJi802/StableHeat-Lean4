import StableHeat.Laws.Moments

/-!
# Determining classes of bounded products

Only multiplication by a single coordinate must preserve the test family.
Weierstrass approximation is used one coordinate at a time.
-/
noncomputable section
namespace StableHeat.Laws
open Set Real MeasureTheory Filter Topology Heat

variable {α : Type*} [m : MeasurableSpace α]
  {T : Set (α → ℝ)} {μ ν : Measure α} {F Y : α → ℝ}

def Agree (T : Set (α → ℝ)) (μ ν : Measure α) :=
  ∀ F ∈ T, (∫ x, F x ∂μ) = ∫ x, F x ∂ν

def Multiplier (T : Set (α → ℝ)) (Y : α → ℝ) : Prop :=
  Observable Y ∧ ∀ F ∈ T, (fun x => F x*Y x) ∈ T

def good (T : Set (α → ℝ)) : Set (Set α) :=
  {s | MeasurableSet s ∧ ∀ μ ν : Measure α, IsFiniteMeasure μ → IsFiniteMeasure ν →
    Agree T μ ν → Agree T (μ.restrict s) (ν.restrict s)}

lemma Multiplier.power (h : Multiplier T Y) (hf : F ∈ T) (n : ℕ) :
    (fun x => F x*(Y x)^n) ∈ T := by
  induction n with
  | zero => simpa using hf
  | succ n ih => simpa only [pow_succ,← mul_assoc] using h.2 _ ih

lemma Multiplier.preimage (h : Multiplier T Y) (ht : ∀ F ∈ T, Observable F)
    {s : Set ℝ} (hs : MeasurableSet s) : Y ⁻¹' s ∈ good T := by
  refine ⟨h.1.meas hs,?_⟩
  intro μ ν hμ hν he F hF
  have e : Moments μ ν F Y := fun n => he _ (h.power hF n)
  exact e.restrict (ht _ hF) h.1 hs

lemma good_univ (T : Set (α → ℝ)) : univ ∈ good T := by
  refine ⟨MeasurableSet.univ,fun μ ν _ _ h => ?_⟩
  simpa using h

lemma good_pi (T : Set (α → ℝ)) : IsPiSystem (good T) := by
  intro s hs t ht _
  refine ⟨hs.1.inter ht.1,?_⟩
  intro μ ν hμ hν he
  rw [← Measure.restrict_restrict hs.1,← Measure.restrict_restrict hs.1]
  exact hs.2 _ _ inferInstance inferInstance (ht.2 _ _ hμ hν he)

theorem Agree.ext [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : Agree T μ ν) (h1 : (fun _ => (1:ℝ)) ∈ T) (ht : ∀ F ∈ T, Observable F)
    (hg : ∀ M : MeasurableSpace α, (∀ Y, @Multiplier α m T Y → Measurable[M] Y) → m ≤ M) :
    μ = ν := by
  have eq : m = MeasurableSpace.generateFrom (good T) :=
    le_antisymm (hg _ fun _ hy _ hs =>
      MeasurableSpace.measurableSet_generateFrom (hy.preimage ht hs))
      (MeasurableSpace.generateFrom_le fun _ hs => hs.1)
  apply Measure.ext_of_generateFrom_of_iUnion (good T) (fun _ => univ) eq (good_pi T)
    (by ext x; exact ⟨fun _ => trivial, fun _ => mem_iUnion.mpr ⟨0,trivial⟩⟩) (fun _ => good_univ T) (fun _ => measure_ne_top μ _)
  intro s hs
  have e := hs.2 _ _ inferInstance inferInstance he _ h1
  simp only [integral_const,smul_eq_mul,mul_one,measureReal_def,
    Measure.restrict_apply_univ] at e
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _) |>.mp e

end StableHeat.Laws
