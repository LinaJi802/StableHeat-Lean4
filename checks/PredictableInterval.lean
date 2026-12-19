import checks.StoppedMaximalBound

noncomputable section
namespace StableHeat.Cut.ShortDip
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Growth.SourceStop (Bounded Endpoint)
open Growth.Sampling.Quadratic (Cutoff)
open ProbabilityTheory Function
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

open Poisson (Known predict predict_time)
def during (τ σ : World → ℝ) (F : World → Mark → ℝ) (w : World) (p : Mark) :=
  if p.1 ∈ Ioc (τ w) (σ w) then F w p else 0

lemma predictable_interval (hτ : Bounded (flow a) τ) (hσ : Bounded (flow a) σ) :
    MeasurableSet[predict (flow a)] {q : World × Mark | q.2.1 ∈ Ioc (τ q.1) (σ q.1)} := by
  have hu := (cutoff hτ).predictable
  have hv := (cutoff hσ).predictable
  refine ((predict_time (flow a)) (hu.compl.inter hv)).congr ?_
  ext q
  simp only [mem_preimage,mem_inter_iff,mem_compl_iff,Set.mem_ofPred_eq,not_le,mem_Ioc]

lemma during_known (hτ : Bounded (flow a) τ) (hσ : Bounded (flow a) σ)
    (hf : Known (flow a) F) : Known (flow a) (during τ σ F) := by
  let _ := predict (flow a)
  exact Measurable.ite (predictable_interval hτ hσ) hf measurable_const

lemma during_aware (hτ : Bounded (flow a) τ) (hσ : Bounded (flow a) σ)
    (hf : Aware a F) (hk : Known (flow a) F) : Aware a (during τ σ F) := by
  have hm := (during_known hτ hσ hk).meas
  refine ⟨hm,?_,hf.int.norm.mono' hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)⟩
  · intro w p q hp
    simp only [during,mem_Ioc,before hτ hp,← not_lt (a := σ _),before hσ hp,hf.early _ _ _ hp]
  · simp only [uncurry,during,Real.norm_eq_abs]
    split <;> simp

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.predictable_interval
#print axioms StableHeat.Cut.ShortDip.during_known
#print axioms StableHeat.Cut.ShortDip.during_aware

