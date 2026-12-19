import checks.SinkAtPoint
import StableHeat.Gap.Approach

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)

def state (u : SpaceTime) (t) := renorm t (u t)
def step (u : SpaceTime) (s t) := renorm t (P (t-s) (u s))
def energy (u : SpaceTime) (t) := normSq (state u t)
def freeEnergy (u : SpaceTime) (s t) := normSq (step u s t)

lemma normSq_mono (hf : ∀ x, 0 ≤ f x) (hg : MemLp g 2 m)
    (hm : Measurable f) (h : ∀ x, f x ≤ g x) :
    MemLp f 2 m ∧ normSq f ≤ normSq g := by
  have hi : MemLp f 2 m := hg.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hf x)]
    exact h x)
  exact ⟨hi,integral_mono (Gap.square_int hi) (Gap.square_int hg)
    fun x => pow_le_pow_left₀ (hf x) (h x) _⟩

namespace Subheat
variable (U : Subheat s u)
include U

lemma compare_step (hs : 0 < s) (ht : s < t) (x) :
    state u t x ∈ Icc (0:ℝ) (step u s t x) :=
  ⟨div_nonneg (U.nn t ht.le _) (K_pos (hs.trans ht) _).le,
    div_le_div_of_nonneg_right (U.free ht.le _) (K_pos (hs.trans ht) _).le⟩

lemma free_gradient (hs : 0 < s) (ht : s < t) (hm : MemLp (state u s) 2 m) :
    ∃ g, H1 (step u s t) g ∧
      freeEnergy u s t + (t-s)/s * normSq g ≤ energy u s :=
  Gap.heat_energy hs ht (U.data le_rfl).meas hm

lemma free_mem (hs : 0 < s) (ht : s < t) (hm : MemLp (state u s) 2 m) :
    MemLp (step u s t) 2 m := by
  obtain ⟨_,h,_⟩ := U.free_gradient hs ht hm
  exact h.f_mem

theorem sandwiched (hs : 0 < s) (ht : s < t) (hm : MemLp (state u s) 2 m) :
    MemLp (state u t) 2 m ∧
    energy u t ≤ freeEnergy u s t ∧ freeEnergy u s t ≤ energy u s := by
  obtain ⟨g,h,h'⟩ := U.free_gradient hs ht hm
  obtain ⟨h₁,h₂⟩ := normSq_mono (fun x => (U.compare_step hs ht x).1) h.f_mem
    (Gap.renorm_meas (U.data ht.le).meas _) (fun x => (U.compare_step hs ht x).2)
  exact ⟨h₁,h₂,(le_add_of_nonneg_right (mul_nonneg
    (div_nonneg (sub_nonneg.mpr ht.le) hs.le)
    (show 0 ≤ normSq g from integral_nonneg fun _ => sq_nonneg _))).trans h'⟩

end Subheat

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.state
#print axioms Manuscript.LinearEstimate.step
#print axioms Manuscript.LinearEstimate.energy
#print axioms Manuscript.LinearEstimate.freeEnergy
#print axioms Manuscript.LinearEstimate.normSq_mono
#print axioms Manuscript.LinearEstimate.Subheat.compare_step
#print axioms Manuscript.LinearEstimate.Subheat.free_gradient
#print axioms Manuscript.LinearEstimate.Subheat.free_mem
#print axioms Manuscript.LinearEstimate.Subheat.sandwiched

