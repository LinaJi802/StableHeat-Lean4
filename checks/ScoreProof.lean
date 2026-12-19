import checks.SelectionScore
import checks.CutLawProof
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

open Selection.Randomized

def levels (H : Mix.Bounds) : Levels := ⟨H.c₁,H.c₂,H.c₃,H.C₀,H.p₁,H.p₂,H.p₃,H.p₀⟩

theorem regular {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) : Regular.{u} a (build a) := by
  intro Ω m P hP 𝓕 N hn d hd μ
  exact ⟨(cutoff_iff (bundle hn)).mpr (Statement.cutoff_equation _ ha hd μ),
    fun _ he => Statement.cutoff_order (bundle hn) ha hd he⟩

theorem least_eq (J : ℕ) (f : ℕ → ℝ) :
    least J f = Selection.Randomized.least J f := by
  induction J with
  | zero => rfl
  | succ i ih => exact congrArg (fun t => min t (f (i+1))) ih

theorem taper_eq (H : Mix.Bounds) (η : ℝ) (J : ℕ) :
    taper (levels H) η J = Selection.Randomized.taper H η J := by
  funext z
  rw [taper,least_eq]
  rfl

theorem score_spec (H : Mix.Bounds) (η : ℝ) (J : ℕ) : scoreSpec (levels H) η J := by
  rw [scoreSpec,taper_eq]
  refine ⟨taper_cont ..,taper_range H η J,?_,?_⟩
  · intro z h₁ h₂ h₃
    have hg : 1 ≤ raw H η J z := by
      refine le_min (le_min ((le_div_iff₀ (div_pos H.p₁ two_pos)).mpr ?_)
        ((le_div_iff₀ H.p₂).mpr ?_)) (le_min ((le_div_iff₀ H.p₃).mpr ?_) (le_least ?_))
      · linarith only [show H.c₁ ≤ z.1 from h₁.1]
      · linarith only [show z.1 ≤ H.c₂ from h₁.2]
      · linarith only [show z.2.1 ≤ H.c₃ from h₂]
      intro i hi
      linarith only [show z.2.2 i ≤ η*i+H.C₀ from h₃ i hi]
    rw [Selection.Randomized.taper,min_eq_left hg,max_eq_right zero_le_one]
  intro z hp
  have hv := (lt_min_iff.mp ((lt_max_iff.mp hp).resolve_left (lt_irrefl _))).2
  simp only [raw,lt_min_iff] at hv
  refine ⟨⟨(sub_pos.mp ((div_pos_iff_of_pos_right (div_pos H.p₁ two_pos)).mp hv.1.1)).le,
    (sub_pos.mp ((div_pos_iff_of_pos_right H.p₂).mp hv.1.2)).le⟩,
    (sub_pos.mp ((div_pos_iff_of_pos_right H.p₃).mp hv.2.1)).le,fun i hi => ?_⟩
  exact (sub_pos.mp (hv.2.2.trans_le (least_le hi))).le

end Marks

end Manuscript

#print axioms Manuscript.Marks.regular
#print axioms Manuscript.Marks.least_eq
#print axioms Manuscript.Marks.taper_eq
#print axioms Manuscript.Marks.score_spec

