import checks.LocalFamily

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


variable {V V₀ : ℕ → Track Ω} {ζ : ℕ → Ω → ℝ} {fees : ℕ → Fee Ω}

variable (D₀ : Family Q N T ρ s σ E ζ V V₀ L B)
include D₀

local notation "Iᵍ" => multiplicative (along V₀) (effLog s σ E)
local notation "Iⁿ" => fun n => multiplicative (V₀ n) (effLog s (ζ n) E)

lemma Family.reached : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, agrees T (V n) (along V) w ∧
    (∀ r ∈ Ioc (0:ℝ) T, V₀ n r w = along V₀ r w) ∧ (ζ n w = σ w) := by
  have ha := along_left D₀.approach fun n => (D₀.localLaw n).trace
  filter_upwards [D₀.approach,D₀.match_along,ha,D₀.reach] with w hh he hl hr
  filter_upwards [hh,hl,hr] with n hn hn' hn''
  exact ⟨fun r ht => (hn _ ht).trans (he _ ht).symm,hn',hn''⟩

lemma Family.changes : Changes Q N T (along V) (along V₀) Iᵍ := by
  refine ⟨multiplicative_mark D₀.trace.past (D₀.cut.mark (like_mark D₀.mark s)),?_⟩
  filter_upwards [D₀.reached,ae_all_iff.mpr fun n => (D₀.localLaw n).points.jumps]
    with w hw hj p hp hn
  obtain ⟨n,ha,hb,hc⟩ := hw.exists
  have he := hj n p hp hn
  simpa only [multiplicative,pastValue,effLog,paidUntil,hc,ha _ (Ioc_subset_Icc_self hp),hb _ hp]
    using he

lemma Family.fee_eq :
    ∀ᵐ q ∂roll Q a 0 T, ∀ᶠ n in atTop, Iⁿ n q = Iᵍ q := by
  filter_upwards [roll_event D₀.reached a 0 T,roll_time Q a 0 T] with q hh ht
  filter_upwards [hh] with n hn
  simp only [multiplicative,pastValue,effLog,paidUntil,hn.2.2,hn.2.1 _ ht]

lemma Family.fee_dom (n) :
    ∀ᵐ q ∂roll Q a 0 T, Iⁿ n q = 0 ∨ Iⁿ n q = Iᵍ q := by
  have ht := agree_before (D₀.localLaw n).trace D₀.trace (D₀.seq n) (by
    filter_upwards [D₀.matchPath n,D₀.match_along] with w hw ha t h
    rw [hw _ h,ha _ ⟨le_min h.1 ((D₀.seq n).range w).1,(min_le_left _ _).trans h.2⟩])
  filter_upwards [roll_event ht a 0 T,roll_time Q a 0 T] with q hh hr
  by_cases h : q.2.1 ≤ ζ n q.1
  · right
    simp only [multiplicative,pastValue,effLog,paidUntil,hh _ hr h,ite_eq_left h,
      ite_eq_left (h.trans (D₀.sub n q.1))]
  left
  simp [multiplicative,effLog,paidUntil,h]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Family.reached
#print axioms StableHeat.Growth.Sampling.Quadratic.Family.changes
#print axioms StableHeat.Growth.Sampling.Quadratic.Family.fee_eq
#print axioms StableHeat.Growth.Sampling.Quadratic.Family.fee_dom

