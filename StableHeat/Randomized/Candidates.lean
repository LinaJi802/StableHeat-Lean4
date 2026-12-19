import StableHeat.Randomized.Box

/-! Finite simple candidate sets. Omitting the right endpoint of the band loses no atoms almost surely. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

namespace Randomized
variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}


def closedBand (a : ℝ) (j : ℕ) (p : Mark) :=
  (p.1,p.2.1) ∈ box ∧ p.2.2 ∈ Icc (radius a j) (2*radius a j)

lemma endpoints (ha : 0 < a) (j) :
    ∀ᵐ ω ∂base a, ∀ p, N ω {p} = 1 → (eligible a j p ↔ closedBand a j p) := by
  let Z := 2*radius a j
  have hν : ∀ᵐ z ∂nu a, z ≠ Z :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_iff.mpr (by simp))
  have hz : ∀ᵐ p ∂intensity a, p.2.2 ≠ Z :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hν)
  have hm : MeasurableSet {p : Mark | ¬ p.2.2 ≠ Z} := by
    simp only [not_not]
    exact measurable_snd.snd (measurableSet_singleton _)
  filter_upwards [absence hm (ae_iff.mp hz)] with ω hw p hp
  have he : p.2.2 ≠ Z := by
    by_contra hh
    have hf := measure_mono_null (singleton_subset_iff.mpr (not_not.mpr hh)) hw
    rw [hp] at hf
    exact one_ne_zero hf
  rw [eligible,closedBand,fullBand_eq ha]
  exact and_congr_right fun _ => and_congr_right fun _ => lt_iff_le_and_ne.trans (and_iff_left he)

structure Candidates (a : ℝ) (j : ℕ) (ω : World) (S : Finset Mark) : Prop where
  mem : ∀ p, p ∈ S ↔ eligible a j p ∧ N ω {p} = 1
  simple : ∀ᵐ p ∂N ω, N ω {p} = 1 ∧ N ω (level p.1) = 1

lemma candidates (ha : a ∈ Ioo (1:ℝ) 2) (j) :
    ∀ᵐ ω ∂base a, ∃ S, Candidates a j ω S := by
  let A := {p | eligible a j p}
  have hm : MeasurableSet A := meligible _ _ measurable_id'
  have hf : (∫⁻ ω, N ω A ∂base a) ≠ ∞ := by
    rw [mean_count _ hm]; unfold A; rw [eligible_mass,band_mass ha]
    finiteness
  filter_upwards [ae_lt_top (mN_eval hm) hf,Cloud.simple a] with ω hw hs
  exact ⟨(Cut.finite_atoms hw).toFinset,fun _ => (Cut.finite_atoms hw).mem_toFinset,hs⟩

namespace Candidates
variable (h : Candidates a j ω S)
include h

lemma hit (hp : p ∈ S) : eligible a j p := ((h.mem _).mp hp).1
lemma atom (hp : p ∈ S) : N ω {p} = 1 := ((h.mem _).mp hp).2
lemma time (hp : p ∈ S) (hq : q ∈ S) (ht : p.1 = q.1) : p = q := by
  have hh : N ω (level p.1) = 1 := by
    by_contra hn
    have he := measure_mono_null (singleton_subset_iff.mpr
      (show ¬(N ω {p} = 1 ∧ N ω (level p.1) = 1) from fun hx => hn hx.2)) (ae_iff.mp h.simple)
    rw [h.atom hp] at he
    exact one_ne_zero he
  exact distinct_time (h.atom hp) (h.atom hq) hh ht

lemma restricted (F : Mark → ℝ≥0∞) :
    (∫⁻ p in (↑S : Set Mark), F p ∂N ω) = ∑ p ∈ S, F p := by
  rw [lintegral_finset]
  exact Finset.sum_congr rfl fun p hp => by rw [h.atom hp,mul_one]

lemma total {F : Mark → ℝ≥0∞} (hf : ∀ p, F p ≠ 0 → eligible a j p) :
    (∫⁻ p, F p ∂N ω) = ∑ p ∈ S, F p := by
  have hi : F =ᵐ[N ω] (↑S : Set Mark).indicator F := by
    filter_upwards [h.simple] with p hp
    by_cases hb : F p = 0
    · simp [Set.indicator_apply,hb]
    exact (indicator_of_mem (show p ∈ (↑S : Set Mark) from
      (h.mem _).mpr ⟨hf _ hb,hp.1⟩) F).symm
  rw [lintegral_congr_ae hi,lintegral_indicator S.measurableSet,h.restricted]


end Candidates

end Randomized
end StableHeat.Selection

