import checks.ClassTonelli

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}

lemma payment_sum (h : Candidates a U.j o.1 S) (d μ B K) (f : World → Mark → ℝ) :
    (∫⁻ p, flag (accepted U a d μ B K o.1 o.2 p) * ENNReal.ofReal (f o.1 p) ∂N o.1) =
      ∑' i, ENNReal.ofReal ((singleAccepted U a d μ B K i).indicator
        (fun z => f z.1 (slot a U.j i z)) o) := by
  rw [tsum_eq_sum (s := Finset.range S.card) (fun i hi => by
    rw [ofReal_rank,no (fun he => hi (Finset.mem_range.mpr ((h.occurs_lt i).mp he))),zero_mul]),
    ← h.enum,Finset.sum_image (show InjOn (index a U.j o.1) S from
      fun _ hp _ hq => h.index_unique hp hq)]
  rw [h.total (fun _ hp => (accepted_offer (flag_support hp id)).1)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [ofReal_rank,slot,h.pick_eq hp rfl,
    yes ((h.occurs_iff _).mpr ⟨p,hp,rfl⟩),one_mul]

lemma terminal_by_rank (ha : a ∈ Ioo (1:ℝ) 2) (U : Rule) (d μ B K) :
    (∫⁻ o, terminalSum U a d μ B K o ∂sample a) =
      ∑' i, ∫⁻ o, ENNReal.ofReal (finished U a d μ B K i o) ∂sample a := by
  rw [← lintegral_tsum (fun i => (finished_meas U a d μ B K i).ennreal_ofReal.aemeasurable)]
  refine lintegral_congr_ae ?_
  filter_upwards [good_list ha U.j] with o ho
  exact payment_sum ho.choose_spec d μ B K (earned a d μ U.j)

lemma initial_by_rank (ha : a ∈ Ioo (1:ℝ) 2) (U : Rule) (d μ B K) :
    (∫⁻ o, totalMass U a d μ B K o ∂sample a) =
      ∑' i, ∫⁻ o, ENNReal.ofReal (initialClaim U a d μ B K i o) ∂sample a := by
  rw [← lintegral_tsum (fun i => (initialClaim_meas U a d μ B K i).ennreal_ofReal.aemeasurable)]
  refine lintegral_congr_ae ?_
  filter_upwards [good_list ha U.j] with o ho
  exact payment_sum ho.choose_spec d μ B K (U.massAt a d μ)

variable (hs : Setup a d μ B K H U)
include hs

theorem paid_sum :
    (∫⁻ o, terminalSum U a d μ B K o ∂sample a) =
      ∫⁻ o, totalMass U a d μ B K o ∂sample a := by
  rw [terminal_by_rank hs.ha,initial_by_rank hs.ha]
  refine tsum_congr fun i => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (finished_int hs i) (finished_nn hs i),
    ← ofReal_integral_eq_lintegral_ofReal (initialClaim_int hs i) (initialClaim_nn hs i),paid_mean_by_conditioning hs i]

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.payment_sum
#print axioms StableHeat.Cut.Ranked.terminal_by_rank
#print axioms StableHeat.Cut.Ranked.initial_by_rank
#print axioms StableHeat.Cut.Ranked.paid_sum

