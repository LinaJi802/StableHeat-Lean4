import StableHeat.Count.Keep

/-! Finite lists of accepted points and the exact pathwise inequality at each accepted point. -/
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

variable {S V : Finset Mark}


lemma distinct_time {m : Measure Mark} (hp : m {p} = 1) (hq : m {q} = 1)
    (hs : m (level p.1) = 1) (h : p.1 = q.1) : p = q := by
  by_contra hn
  have hu : {p} ∪ {q} ⊆ level p.1 := union_subset
    (singleton_subset_iff.mpr rfl) (singleton_subset_iff.mpr h.symm)
  have he := measure_mono (μ := m) hu
  rw [measure_union (disjoint_singleton.mpr hn) (measurableSet_singleton _),hp,hq,hs] at he
  norm_num at he

structure Roster (a d : ℝ) (μ : State) (B K : ℝ) (U : Rule) (ω : World) (S : Finset Mark) : Prop where
  mem : ∀ p, p ∈ S ↔ U.take a d μ B K ω p ∧ N ω {p} = 1
  simple : ∀ᵐ p ∂N ω, N ω {p} = 1 ∧ N ω (level p.1) = 1

lemma rosters (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (d μ B K) (U : Rule) :
    ∀ᵐ ω ∂base a, ∃ S, Roster a d μ B K U ω S := by
  let A := {p | valid a U.j p}
  have hm : MeasurableSet A := mvalid _ _ measurable_id'
  have hf : (∫⁻ ω, N ω A ∂base a) ≠ ∞ := by
    rw [mean_count _ hm]; unfold A; rw [valid_mass,band_mass ha hl]
    finiteness
  filter_upwards [ae_lt_top (mN_eval hm) hf,Cloud.simple a] with ω hw hs
  have hc : N ω {p | U.take a d μ B K ω p} < ∞ :=
    (measure_mono (show {p | U.take a d μ B K ω p} ⊆ A from fun _ h => h.1.1)).trans_lt hw
  exact ⟨(Cut.finite_atoms hc).toFinset,fun _ => (Cut.finite_atoms hc).mem_toFinset,hs⟩

structure Packed (B K b : ℝ) (S : Finset Mark) : Prop where
  time : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q
  box : ∀ p ∈ S, p.1 ∈ Icc (1:ℝ) 2 ∧ |p.2.1| ≤ 1/4
  limit : ∀ q ∈ S, ∑ p ∈ S, price B b p q ≤ ENNReal.ofReal K

namespace Roster
variable (h : Roster a d μ B K U ω S)
include h

lemma take (hp : p ∈ S) : U.take a d μ B K ω p := ((h.mem _).mp hp).1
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

lemma total {F : Mark → ℝ≥0∞} (hf : ∀ p, F p ≠ 0 → U.take a d μ B K ω p) :
    (∫⁻ p, F p ∂N ω) = ∑ p ∈ S, F p := by
  have hi : F =ᵐ[N ω] (↑S : Set Mark).indicator F := by
    filter_upwards [h.simple] with p hp
    by_cases hb : F p = 0
    · simp [Set.indicator_apply,hb]
    exact (indicator_of_mem (show p ∈ (↑S : Set Mark) from
      (h.mem _).mpr ⟨hf _ hb,hp.1⟩) F).symm
  rw [lintegral_congr_ae hi,lintegral_indicator S.measurableSet,h.restricted]

lemma packed : Packed B K (weight a U.j) S := by
  refine ⟨fun _ hp _ hq => h.time hp hq,fun _ hp =>
    ⟨slab_time (h.take hp).1.1.1,slab_space (h.take hp).1.1.1⟩,fun q hq => ?_⟩
  let F := fun p => flag (U.offer a d μ ω p)*price B (weight a U.j) p q
  have he : ∑ p ∈ S, price B (weight a U.j) p q = ∑ p ∈ S, F p :=
    Finset.sum_congr rfl fun p hp => by unfold F; rw [yes (h.take hp).1,one_mul]
  rw [he,← h.restricted]
  exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans (h.take hq).2

end Roster
end StableHeat.Selection

