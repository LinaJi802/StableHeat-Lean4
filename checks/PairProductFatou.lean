import checks.RemoveProductCap
import checks.LocalSupermartingale
import StableHeat.Poisson.Limit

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

lemma local_eventual (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hf : Mask f L) (hg : Mask g L) (t : ℝ) :
    ∀ᵐ w ∂base a, ∀ᶠ n : ℕ in atTop, localProduct a d u v f g L n t w =
        pairProduct a d u v f g L t w := by
  filter_upwards [cap_late ha hd u v t,hu.evolves ha hd,hv.evolves ha hd] with w hw ho hp
  let r := haltTime (pairExit a d u v f g) t w
  filter_upwards [hw,bond_exact hf hg (ho r) (hp r)] with n hn he
  rw [localProduct,held,halt_eq_pair hn]
  exact he

theorem pair_budget (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hf : Mask f L) (hg : Mask g L)
    (h : ∀ y, f y*g y = 0) (ht : 0 ≤ t) :
    Budget (base a) (pairProduct a d u v f g L t) (net u * net v) := by
  have he := local_eventual ha hd hu hv hf hg t
  have hi := fatou_bound (Y := fun n : ℕ => localProduct a d u v f g L n t)
    (X := pairProduct a d u v f g L t) (P := base a)
    (fun n => local_int _ _ _ _ hf hg (Nat.cast_nonneg _) ht)
    (fun n => ae_of_all _ fun w => local_nn _ _ _ _ _ _ _ (Nat.cast_nonneg _) _ w)
    (he.mono fun _ hw => tendsto_const_nhds.congr' (hw.mono fun _ h' => h'.symm))
    (fun n => local_estimate ha hd hu hv hf hg h (Nat.cast_nonneg _) ht)
  refine ⟨?_,hi.1,hi.2⟩
  filter_upwards [he] with w hw
  obtain ⟨n,hn⟩ := hw.exists
  rw [← hn]
  exact local_nn _ _ _ _ _ _ _ (Nat.cast_nonneg _) _ _

lemma discount_le (hf : Mask f L) (hg : Mask g L)
    (hu : Ordered (evolve a d u t w)) (hv : Ordered (evolve a d v t w)) (hk : 0 ≤ K) :
    discounted a d u v f g L K t w ≤ fullValue a d u v f g L t w :=
  mul_le_mul_of_nonneg_left (mul_le_mul (cap_mono (hf.mass hu).1 _)
    (cap_mono (hg.mass hv).1 _) (cap_nn hk _) (hf.mass hu).1) (reduction_pos ..).le

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.local_eventual
#print axioms StableHeat.Cut.Concentration.pair_budget
#print axioms StableHeat.Cut.Concentration.discount_le

