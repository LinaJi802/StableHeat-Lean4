import checks.PairExitTime

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Manuscript.Details (inf_lower inf_strict)
open ProbabilityTheory
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L h : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

theorem pair_exit_exact (hf : Mask f L) (hg : Mask g L)
    (hu : regularPair (walk a d u w)) (hv : regularPair (walk a d v w)) :
    pairExit a d u v f g w = sInf {z : WithTop ℝ | ∃ t : ℝ, z = ↑t ∧ 0 ≤ t ∧
      (localTest f (evolve a d u t w) < net (evolve a d u t w)/2 ∨
       localTest g (evolve a d v t w) < net (evolve a d v t w)/2)} := by
  rw [pairExit,alarm_eq (worse_right hf hg hu hv)]
  congr 1
  ext z
  simp only [mem_ofPred_eq,worse,deficit,lt_max_iff,sub_pos]
  refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact or_congr (by constructor <;> intro h <;> linarith only [h])
    (by constructor <;> intro h <;> linarith only [h])

lemma exit_by_failure (hf : Mask f L) (hg : Mask g L)
    (hu : regularPair (walk a d u w)) (hv : regularPair (walk a d v w))
    (ht : 0 ≤ t) (h :
      localTest f (evolve a d u t w) < net (evolve a d u t w)/2 ∨
      localTest g (evolve a d v t w) < net (evolve a d v t w)/2) :
    pairExit a d u v f g w ≤ ↑t := by
  rw [pair_exit_exact hf hg hu hv]
  refine csInf_le ⟨↑(0:ℝ),?_⟩ ⟨t,rfl,ht,h⟩
  rintro _ ⟨r,rfl,hr,_⟩
  exact WithTop.coe_le_coe.mpr hr

lemma immediate_exit (hf : Mask f L) (hg : Mask g L)
    (hu : regularPair (walk a d u w)) (hv : regularPair (walk a d v w))
    (h : localTest f (evolve a d u 0 w) < net (evolve a d u 0 w)/2 ∨
      localTest g (evolve a d v 0 w) < net (evolve a d v 0 w)/2) :
    pairExit a d u v f g w = ↑(0:ℝ) :=
  le_antisymm (exit_by_failure hf hg hu hv le_rfl h) (alarm_nn ..)

lemma pair_before (hf : Mask f L) (hg : Mask g L)
    (hu : regularPair (walk a d u w)) (hv : regularPair (walk a d v w))
    (ht : 0 ≤ t) (h : ↑t < pairExit a d u v f g w) :
    net (evolve a d u t w) ≤ 2 * localTest f (evolve a d u t w) ∧
    net (evolve a d v t w) ≤ 2 * localTest g (evolve a d v t w) := by
  by_contra! hh
  apply h.not_ge
  apply exit_by_failure hf hg hu hv ht
  rcases le_or_gt (net (evolve a d u t w)) (2 * localTest f (evolve a d u t w)) with ha|ha
  · right
    linarith only [hh ha]
  · left
    linarith only [ha]

lemma limited_before (hf : Mask f L) (hg : Mask g L)
    (hu : regularPair (walk a d u w)) (hv : regularPair (walk a d v w))
    (ht : 0 ≤ t) (h : ↑t < pairLimitTime a d u v f g K w) :
    inside f K (evolve a d u t w) ∧ inside g K (evolve a d v t w) := by
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨hi,hj⟩ := pair_before hf hg hu hv ht h₁
  obtain ⟨hr,hs⟩ := max_le_iff.mp (sub_nonpos.mp (alarm_before (over_right hu hv K) ht h₂))
  exact ⟨⟨hr,hi⟩,⟨hs,hj⟩⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.pair_exit_exact
#print axioms StableHeat.Cut.Concentration.exit_by_failure
#print axioms StableHeat.Cut.Concentration.immediate_exit
#print axioms StableHeat.Cut.Concentration.pair_before
#print axioms StableHeat.Cut.Concentration.limited_before

