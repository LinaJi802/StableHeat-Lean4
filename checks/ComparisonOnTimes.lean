import checks.RemovePotential

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}
variable {β : ℝ}


namespace LocalizedChange
variable (H : LocalizedChange a h C V W)
include H

theorem compare (hs : MeasurableSet S) (hp : 0 < s) (ht : s ≤ t)
    (hu : Killed s t W u) (hv : Killed s t (omitOn S V W) v)
    (hn : ∀ r ∈ Icc s t, ∀ x, 0 ≤ u r x) (hm : ∀ r ∈ Icc s t, ∀ x, 0 ≤ v r x)
    (he : u s = v s) (x) :
    v t x ∈ Icc (u t x) (exp (C * ∫ r in Ioc s t ∩ S, scalePrice a h r) * u t x) := by
  refine ⟨hu.bound_from_order hv ht (H.full_regime hp ht).rate hm
    (fun _ => le_of_eq (congrFun he _)) (fun r hr y =>
      sub_nonneg.mp (H.reduced_cost S (hp.trans_le hr.1) y).1) _,?_⟩
  have hi := ((removed_rate H.range H.scale H.factor hs).int _ (hp.trans_le ht)).mono_set
    (uIcc_subset_uIcc_right (mem_uIcc_of_le hp.le ht))
  rw [← removedPrice_integral hs ht]
  exact hv.integrated_comparison hu ht (H.reduced_regime hs hp ht).rate hn
    (fun _ => le_of_eq (congrFun he.symm _)) hi
    (fun _ hr y => (H.reduced_cost S (hp.trans_le hr.1) y).2) _

theorem propagate (hs : MeasurableSet S) (hp : 0 < s) (ht : s ≤ t) (hf : Data f) :
    ∃ u v : SpaceTime, Killed s t W u ∧ Killed s t (omitOn S V W) v ∧
      u s = f ∧ v s = f ∧ ∀ r ∈ Icc s t, ∀ x,
        0 ≤ u r x ∧ v r x ∈ Icc (u r x)
          (exp (C * ∫ z in Ioc s r ∩ S, scalePrice a h z) * u r x) := by
  obtain ⟨u,hu,hu',hn⟩ := (H.full_regime hp ht).solve_nn hf
  obtain ⟨v,hv,hv',hm⟩ := (H.reduced_regime hs hp ht).solve_nn hf
  refine ⟨u,v,hu,hv,hu',hv',fun r hr x => ⟨hn _ hr x,?_⟩⟩
  exact H.compare hs hp hr.1 (hu.restrict le_rfl hr.2) (hv.restrict le_rfl hr.2)
    (fun _ h => hn _ (Icc_subset_Icc_right hr.2 h))
    (fun _ h => hm _ (Icc_subset_Icc_right hr.2 h)) (hu'.trans hv'.symm) x

theorem propagate_from_zero (hs : MeasurableSet S) (hu : FromZero K W u) :
    ∃ v, FromZero K (omitOn S V W) v ∧ ∀ t > 0, ∀ x,
      v t x ∈ Icc (u t x) (exp (C * ∫ r in Ioc 0 t ∩ S, scalePrice a h r) * u t x) := by
  obtain ⟨c,hc⟩ := H.reduced_clip hs
  refine ⟨_,hc.initial,fun t ht x => ⟨hu.order hc.initial
    (fun _ hr y => sub_nonneg.mp (H.reduced_cost S hr y).1) ht x,?_⟩⟩
  rw [← removedPrice_integral hs ht.le]
  exact hc.initial.compare_integrable hu (removed_rate H.range H.scale H.factor hs)
    (fun _ hr y => (H.reduced_cost S hr y).2) ht x

end LocalizedChange

end StableHeat.Mix

#print axioms StableHeat.Mix.LocalizedChange.compare
#print axioms StableHeat.Mix.LocalizedChange.propagate
#print axioms StableHeat.Mix.LocalizedChange.propagate_from_zero

