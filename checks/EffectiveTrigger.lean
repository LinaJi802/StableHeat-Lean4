import checks.TriggeredMass
import checks.EffectivePair

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

open Selection (relax major weight weight_pos)
open Selection.Randomized (lowerJump effective_pair pulse_window)

theorem trigger_effective (ha : a ∈ Ioo (1:ℝ) 2) (H : Mix.Bounds) :
    ∀ᶠ J in atTop, ∀ {η L d : ℝ} {D : Set State} {ν : State} {x v z : ℝ},
      Trigger a η L (levels H) J D ν x v z → d ∈ Ioc 0 (weight a J / J) →
      let l := jump a d v (lo a J z)
      let h := jump a d v (hi a J z)
      let m := credit a J v z
      v ∈ Icc (H.c₁/2 * (Mix.grid J)^γ a) (2*H.c₂ * (Mix.grid J)^γ a) ∧
      0 < l ∧ 0 < h ∧ h - l = m ∧
      m ∈ Icc (lowerJump a (relax H) * weight a J) (major a (relax H) * weight a J) ∧
      Cut.place ν x h = Cut.place (Cut.place ν x l) x m := by
  have hp := zero_lt_one.trans ha.1
  filter_upwards [effective_pair ha (relax H)] with J he η L d D ν x v z ht hd
  have h₀ : 0 < taper (levels H) η J (reading a L J x ν v) := by
    have h := ht.2.2
    unfold grade at h
    split at h
    · assumption
    exact absurd h (lt_irrefl _)
  have hb : Mix.pulse a (Mix.grid J)*v ∈ Icc (relax H).c₁ (relax H).c₂ :=
    ((score_spec H η J).2.2.2 _ h₀).1
  have hv := pos_of_mul_pos_right ((relax H).p₁.trans_le hb.1)
    (Mix.pulse_pos a (Mix.grid_pos J)).le
  have hz := ht.2.1
  rw [band_eq hp] at hz
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := he hv.le hb hz hd
  rw [lo_eq hp,hi_eq hp]
  exact ⟨(pulse_window ..).mp hb,h₁,h₂,h₃,h₄,h₅ ν x⟩

end Marks

end Manuscript

#print axioms Manuscript.Marks.trigger_effective

