import checks.ContinuousStoppedDrift
import checks.PairOfLogLimits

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

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


variable {ρ' : Ω × Mark → ℝ≥0∞}

variable (M : GapModel Q N T ρ X X₀ Y Y₀ J K E)
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
variable (R : Ceiling Q N T s σ X Y E B) (hc : 0 < c) (hi : ∀ᵐ w ∂Q, c ≤ X 0 w)
include M R hc hi
local notation "Hʳ" => localTilt Q N T s σ X Y E
local notation "β₁" => gainFactor s σ E
local notation "ρ₁" => gainFactor s σ E * ρ

local notation "Mᵣ" => martPart a (signedLog N s X Y E) (likeDrift ρ ρ₁ s E)
local notation "Mᵍ" => martPart a (logPart s X) (after s (logBill ρ ρ₁))

lemma GapModel.mart_read (ht : t ∈ Icc (0:ℝ) T) :
    Measurable[ℱ t] (Mᵣ t) ∧ Measurable[ℱ t] (Mᵍ t) := by
  have h₁ := M.balance.meas
  have h₂ := (M.shift R hc hi).tilted.meas
  refine ⟨martPart_read (M.signed_read R.beginAt.1 ht) (likeDrift_mark h₁ h₂ M.mark s) _,
    martPart_read ?_ (after_mark (logBill_mark h₁ h₂) s) _⟩
  have hm : min t s ∈ Icc (0:ℝ) T := ⟨le_min ht.1 R.beginAt.1,(min_le_left _ _).trans ht.2⟩
  exact (M.gap.trace.read t ht).log.sub
    ((M.gap.trace.read _ hm).log.mono (ℱ.mono (min_le_left _ _)) le_rfl)

omit hc hi [IsProbabilityMeasure Q] [IsProbabilityMeasure P] in
lemma GapModel.logPart_right :
    ∀ᵐ w ∂Q, rightUpTo (logPart s X) σ w := by
  filter_upwards [M.gap.trace.right,M.bound] with w hx hu t ht
  obtain ⟨δ,hδ,hb⟩ := hu
  have hd : t ∈ Icc (0:ℝ) T := ⟨ht.1,(ht.2.trans_le (R.cut.range _).2).le⟩
  have hh := ((hx t hd).log (hδ.trans_le (hb t hd).1).ne').mono_left (right_before R.cut ht)
  rcases lt_or_ge t s with h|h
  · rw [logPart,min_eq_left h.le,sub_self]
    apply tendsto_const_nhds.congr'
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with t ht'
      rw [logPart,min_eq_left (le_of_lt ht'),sub_self]
  · rw [logPart,min_eq_right h]
    refine (hh.sub_const (log (X s w))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [logPart,min_eq_right (h.trans hr)]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.mart_read
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.logPart_right

