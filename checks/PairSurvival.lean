import checks.StoppedPairCalculus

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
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

def survivalValue (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (t : ℝ) :=
  (running (pairExit a d u v f g) t).indicator (plain a d u v f g t)

lemma survival_read (a d u v) (hf : Mask f L) (hg : Mask g L) (t) :
    Measurable[flow a t] (survivalValue a d u v f g t) :=
  ((read_tested a d u.1 u.2 hf.reg.bb t).mul
    (read_tested a d v.1 v.2 hg.reg.bb t)).indicator
      (running_read (pair_stops a d u v hf hg) t)

lemma survival_eq (he : w ∈ running (pairExit a d u v f g) t) (L) :
    survivalValue a d u v f g t w = exp (4*L*t) * pairProduct a d u v f g L t w := by
  have hh : ↑t < pairExit a d u v f g w := he
  rw [survivalValue,indicator_of_mem he,pairProduct,held,halt_of_le hh.le,fullValue,
    reduction,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

lemma survival_le (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hf : Mask f L) (hg : Mask g L)
    (h : ∀ y, f y*g y = 0) (ht : 0 ≤ t) :
    survivalValue a d u v f g t ≤ᵐ[base a] fun w =>
      exp (4*L*t) * pairProduct a d u v f g L t w := by
  filter_upwards [(stopped_pair ha hd hu hv hf hg h).product.2 t ht] with w hw
  by_cases he : w ∈ running (pairExit a d u v f g) t
  · exact (survival_eq he L).le
  rw [survivalValue,indicator_of_notMem he]
  exact mul_nonneg (exp_pos _).le hw

/-- The expectation on the common future, for each fixed ordered
post-mark pair. The product is taken only on strict survival. -/
theorem surviving_product (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hf : Mask f L) (hg : Mask g L)
    (h : ∀ y, f y*g y = 0) (ht : 0 ≤ t) :
    Budget (base a) (survivalValue a d u v f g t) (exp (4*L*t) * (net u * net v)) := by
  obtain ⟨hm,hn⟩ := (stopped_pair ha hd hu hv hf hg h).product
  have hk := hm.setIntegral_le (show (0:ℝ≥0) ≤ ⟨t,ht⟩ from ht) MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ] at hk
  have hi : Budget (base a) (pairProduct a d u v f g L t) (net u * net v) :=
    ⟨hn t ht,hm.integrable ⟨t,ht⟩,hk.trans (pair_budget ha hd hu hv hf hg h le_rfl).le⟩
  refine (hi.scale (exp_pos (4*L*t)).le).mono
    ((survival_read a d u v hf hg t).mono ((flow a).le _) le_rfl) ?_
    (survival_le ha hd hu hv hf hg h ht)
  filter_upwards [hn t ht] with w hw
  by_cases he : w ∈ running (pairExit a d u v f g) t
  · rw [survival_eq he L]
    exact mul_nonneg (exp_pos _).le hw
  rw [survivalValue,indicator_of_notMem he]
  exact le_rfl

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.survival_read
#print axioms StableHeat.Cut.Concentration.survival_eq
#print axioms StableHeat.Cut.Concentration.surviving_product

