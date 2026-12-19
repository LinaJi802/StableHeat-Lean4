import checks.PointSourceBarriers
import checks.TwoProfiles

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}
open Mix
variable {L η d ε R : ℝ}
variable {C M : ℝ} {U V F₀ G₀ : SpaceTime}
open Shooting
variable {b l r : ℝ}

lemma compare_log (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Ioo (1:ℝ) 2) (h : a < b) (x : ℝ) :
    (b-1)*log (StableHeat.F b x) ≤ (a-1)*log (StableHeat.F a x) := by
  rw [F_eq ha,F_eq hb]
  let P := canonical a ha
  let Q := canonical b hb
  have hp := (log_lt_log (Q.W_pos x) (P.potential_strict Q h x)).le
  rw [Q.logW_eq,P.logW_eq] at hp
  exact le_of_add_le_add_left (hp.trans' (add_le_add
    (log_le_log (zero_lt_one.trans ha.1) h.le) le_rfl))

lemma local_order_window (ha : a ∈ Ioo (1:ℝ) 2) (hd : d ∈ Ioo (0:ℝ) (1/2)) :
    ∃ l ∈ Ioo (1:ℝ) a, ∃ r ∈ Ioo (1/4:ℝ) (1/2),
      ∀ᶠ b in 𝓝 a, b ∈ Ioo l 2 ∧ (b-1)*d ≤ (l-1)*r := by
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt_iff.mpr
    ⟨hd.2,show (1:ℝ)/4 < 1/2 by norm_num⟩)
  have h : (a-1)*d < (a-1)*r :=
    mul_lt_mul_of_pos_left (max_lt_iff.mp hr).1 (sub_pos.mpr ha.1)
  have he : ∀ᶠ l in 𝓝[<] a, l ∈ Ioo (1:ℝ) a ∧ (a-1)*d < (l-1)*r := by
    have hh : Continuous (fun l : ℝ => (l-1)*r) := by fun_prop
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha.1),
      mem_nhdsWithin_of_mem_nhds (hh.continuousAt.eventually (lt_mem_nhds h))] with l h₁ h₂ h₃
    exact ⟨⟨h₂,h₁⟩,h₃⟩
  obtain ⟨l,hl,hle⟩ := he.exists
  refine ⟨l,hl,r,⟨(max_lt_iff.mp hr).2,hr'⟩,?_⟩
  have hc : Continuous (fun b : ℝ => (b-1)*d) := by fun_prop
  filter_upwards [isOpen_Ioo.mem_nhds (show a ∈ Ioo l 2 from ⟨hl.2,ha.2⟩),
    hc.continuousAt.eventually (gt_mem_nhds hle)] with b hb h
  exact ⟨hb,le_of_lt h⟩

end Details

end Manuscript

#print axioms Manuscript.Details.compare_log
#print axioms Manuscript.Details.local_order_window

