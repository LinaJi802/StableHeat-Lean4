import checks.LocalProductComparison
import StableHeat.HalfLine.Filtration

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

lemma super_of_tests {D : ℝ → World → ℝ}
    (hm : ∀ t, Measurable[flow a t] (D t))
    (hi : ∀ t, 0 ≤ t → Integrable (D t) (base a))
    (hc : ∀ {s t}, 0 ≤ s → s ≤ t → ∀ A, MeasurableSet[flow a s] A →
      (∫ w in A, D t w ∂base a) ≤ ∫ w in A, D s w ∂base a) :
    Supermartingale (fun r : ℝ≥0 => D r) (HalfLine.shorten (flow a)) (base a) := by
  have had : StronglyAdapted (HalfLine.shorten (flow a)) (fun r : ℝ≥0 => D r) :=
    fun r => (hm r).stronglyMeasurable
  rw [← neg_neg (fun r : ℝ≥0 => D r)]
  refine (submartingale_of_setIntegral_le had.neg
    (fun r => (hi r r.2).neg) (fun s t h A hA => ?_)).neg
  simpa only [Pi.neg_apply,integral_neg,neg_le_neg_iff] using! hc s.2 h A hA

theorem bounded_product_supermartingale (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hf : Mask f L) (hg : Mask g L)
    (h : ∀ y, f y*g y = 0) (hk : 0 ≤ K) :
    Supermartingale (fun r : ℝ≥0 => localProduct a d u v f g L K r)
      (HalfLine.shorten (flow a)) (base a) :=
  super_of_tests (local_read a d u v hf hg K)
    (fun _ ht => local_int a d u v hf hg hk ht)
    (fun hs ht _ hA => local_comparison ha hd hu hv hf hg h hk hs ht hA)

lemma local_estimate (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hf : Mask f L) (hg : Mask g L)
    (h : ∀ y, f y*g y = 0) (hk : 0 ≤ K) (ht : 0 ≤ t) :
    (∫ w, localProduct a d u v f g L K t w ∂base a) ≤ net u * net v := by
  have hc := local_comparison ha hd hu hv hf hg h hk (le_refl (0:ℝ)) ht
    (MeasurableSet.univ : MeasurableSet[flow a 0] (univ : Set World))
  rw [setIntegral_univ] at hc
  refine hc.trans ?_
  have he : localProduct a d u v f g L K 0 = bond a d u v f g K 0 := by
    ext w
    rw [localProduct,held,halt_of_le (limited_nn ..),discounted,reduction,
      mul_zero,neg_zero,exp_zero,one_mul]
  rw [he]
  exact bond_zero ha hd hu hv hf hg hk _

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.bounded_product_supermartingale
#print axioms StableHeat.Cut.Concentration.local_estimate

