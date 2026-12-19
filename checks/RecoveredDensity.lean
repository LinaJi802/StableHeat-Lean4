import checks.RestoredPath
import checks.BorelSlice

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable {δ : ℝ} {F : Ω → Lone T}
open SPDE.Dynkin Levy
variable {φ : ℝ → ℝ} {w : ℝ}
open Poisson
variable {A B H V : SPDE.Density Ω} {G : Ω → Lone T}
  {Y : Ω → ℝ} {N : Noise a P ℱ} {I J : ℝ → Ω → ℝ}
variable {D₁ D₂ D₃ : Poisson.Field Ω} {b L : ℝ}
variable {p : StableHeat.Mark} {K : ℝ → Ω → ℝ}
variable {Z : SPDE.Path Ω}
variable {κ : ℕ → ℕ} {q : ℚ} {ψ : ℝ → ℝ} {g' : ℝ → ℝ}
variable {ν : SPDE.State}
variable [IsProbabilityMeasure P]

lemma LimitField.at_times (h : LimitField N μ T u) (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ᵐ t ∂spanTime T, t < T → SPDE.Represents (restore u t w) (u t w) := by
  filter_upwards [h.snapshots ha hT,h.slices] with w hw hs
  choose g hc he using hw.readings
  filter_upwards [ae_all_iff.mpr (fun q => ae_all_iff.mpr (he q)),hs,
    ae_restrict_mem measurableSet_Ioc] with t ht hu ht' hlt
  have hx : restore u t w = pictures u w t := by
    exact determine_state (fun q n =>
      (hw.test (ray_smooth q n) (he q n) (hc q n) ⟨ht'.1.le,hlt⟩).trans (ht q n).symm)
  rw [hx]
  exact snapshot_rep hu

theorem FullField.common (h : FullField N μ u) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ w ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), SPDE.Represents (restore u t w) (u t w) := by
  filter_upwards [ae_all_iff.mpr (fun i => (h i).at_times ha (Nat.cast_nonneg _))] with w hw
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr (fun i => (ae_restrict_iff' measurableSet_Ioc).mp (hw i))]
    with t ht hpos
  obtain ⟨i,hi⟩ := exists_nat_gt t
  exact ht i ⟨hpos,hi.le⟩ hi

theorem FullField.distribution (h : FullField N μ u) (ha : a ∈ Ioo (1:ℝ) 2) :
    Joint.Distribution P (restore u) u := by
  let X := fun p : Ω × ℝ => Restart.readState (Restart.recordState (restore u) p.1) p.2
  have hm : Measurable X := Restart.readState_joint.comp
    (((Restart.mrecordState (X := restore u) fun s hs =>
      (h.adapted ha hs).mono (ℱ.le _) le_rfl).comp measurable_fst).prodMk measurable_snd)
  have he : ∀ᵐ w ∂P, ∀ t ≥ 0, X (w,t) = restore u t w := by
    filter_upwards [h.cadlag ha] with w hw t ht
    exact (congrFun (Restart.recover (X := restore u) hw).2 t).trans
      (congrArg (fun r => restore u r w) (max_eq_left ht))
  have hd : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))),
      (X p : Measure ℝ) = Restart.slice u p := by
    rw [Measure.ae_prod_iff_ae_ae (Restart.mstate_eq hm (Restart.mslice (h 0).pred))]
    filter_upwards [he,h.common ha] with w hw hw'
    filter_upwards [ae_restrict_mem measurableSet_Ioi,hw'] with t ht hr
    rw [hw t (le_of_lt ht)]
    exact hr.rep
  filter_upwards [hd,Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p hp hw ht
  exact (congrArg (fun x : SPDE.State => (x : Measure ℝ)) (hw p.2 (le_of_lt ht))).symm.trans hp

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.LimitField.at_times
#print axioms Manuscript.Mesh.FullField.common
#print axioms Manuscript.Mesh.FullField.distribution

