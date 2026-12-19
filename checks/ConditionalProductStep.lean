import checks.DiscountedTests
import checks.StepByDrift
import checks.HaltGridLimit
import checks.ShiftedVariationLimit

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

lemma step_while_running (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hf : Mask f L) (hg : Mask g L)
    (hk : 0 ≤ K) (hs : 0 ≤ s) (ht : s ≤ t)
    (hA : MeasurableSet[flow a s] A) (hB : A ⊆ running (pairLimitTime a d u v f g K) s) :
    (∫ w in A, discounted a d u v f g L K t w ∂base a) -
    (∫ w in A, discounted a d u v f g L K s w ∂base a) ≤
    ∫ w, errorAt a d u v f g K s t w ∂base a := by
  let E := A ∩ {w | inside f K (evolve a d u s w) ∧ inside g K (evolve a d v s w)}
  have hm : MeasurableSet[flow a s] E :=
    hA.inter ((inside_past a d u hf.reg.bb K s).inter (inside_past a d v hg.reg.bb K s))
  have he : A =ᵐ[base a] E := by
    filter_upwards [walk_regular ha hd u,walk_regular ha hd v] with w hx hy
    exact ⟨fun h => ⟨h,limited_before hf hg hx hy hs (hB h)⟩,fun h => h.1⟩
  have hh := bond_step_drift ha hd hu hv hf hg hk hs ht hm (fun _ h => h.2) (Subset.refl E)
  rw [setIntegral_congr_set he,setIntegral_congr_set he,sub_le_iff_le_add']
  unfold discounted
  rw [integral_const_mul,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hh (reduction_pos _ _).le).trans ?_
  have hp : 0 ≤ ∫ w in E, bond a d u v f g K s w ∂base a :=
    integral_nonneg (fun _ => bond_nn _ _ _ _ _ _ _ _ hk)
  refine le_trans ?_ (reduce_step hs ht hf.pos hp (integral_nonneg (fun _ => error_nn ..)))
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ?_ hp) le_rfl)
    (reduction_pos _ _).le
  linarith only [mul_nonneg hf.pos (sub_nonneg.mpr ht)]

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.step_while_running

