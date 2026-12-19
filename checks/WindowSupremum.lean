import checks.WindowTransport
import checks.ComparisonAtCenter

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE
variable {a s h b : ℝ}

def windowNorm (a h b x s : ℝ) :=
  sSup (range fun z => |diff a h (lowSource a h) b x s z|)

lemma diff_bounded (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hb : 0 < b)
    (hs : 0 < s) (x z : ℝ) :
    |diff a h (lowSource a h) b x s z| ≤ windowNorm a h b x s := by
  have hd := heatTest_data hh x
  have ht := delta_traj ha (hd.scale (low_pos a hh).le) (hd.scale (inv_pos.mpr hb).le)
  obtain ⟨B,hB⟩ := (ht.bb s hs).bound
  exact le_csSup ⟨B,forall_mem_range.mpr hB⟩ (mem_range_self z)

/-- The original c′=5/2 and the original starting time 8hW. -/
theorem window_propagate (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ C > 0, ∀ h > 0, ∀ b ∈ Ioc (0:ℝ) (h^γ a), ∀ x : ℝ,
    let W := logWidth a h b
    let t := waitTime h W
    let H := t+h
    ∀ s ≥ t, windowNorm a h b x s ≤
      C * W^p a * H^ρ a (Lambda a) * (s+h)^(-Lambda a-1/2) := by
  obtain ⟨B,hB,hl⟩ := transported_at ha (show (0:ℝ) < 1/2 by norm_num)
    (show (5/2:ℝ) ∈ Ioo 0 4 by norm_num)
  have hc : 0 < wideConst a := mul_pos (heatCap_pos ha) (by positivity)
  refine ⟨B*wideConst a,by positivity,?_⟩
  intro h hh b hb x W t H s hs
  have ht : 0 < t := hh.trans_le (interval_geometry hh (width_ge hb.1 hb.2)).1
  have hL := (low_pos a hh).le
  have he := low_mul hh hb.2
  have hd := heatTest_data hh x
  have hf := hd.scale hL
  have hg := hd.scale (inv_pos.mpr hb.1).le
  have ho (w) := mul_le_mul_of_nonneg_right (coeff_le hb.1 he) (hd.nn w)
  let Z := diff a h (lowSource a h) b x
  have hu : UpperOnStrips t Z := by
    intro T hT
    obtain ⟨A,_,hA⟩ := (delta_traj ha hf hg).bound t T ht hT
    exact ⟨A,fun r h' w => (le_abs_self _).trans (hA r h' w)⟩
  have hc' := classical_delta ha hf hg
  have hk := low_scale ha hh (show h ≤ H from le_add_of_nonneg_left ht.le)
  unfold windowNorm
  apply csSup_le (range_nonempty _)
  rintro _ ⟨z,rfl⟩
  rw [mul_assoc B]
  refine hl t ht h hh.le H rfl _ hk _ x Z (hc'.classical ht)
    (fun r _ => delta_nn ha hf hg ho r) hu ?_
    (window_initial ha hh hb.1 hb.2 hL he x) s hs z
  intro r hr w
  refine (hc'.residual ht r w).le.trans ?_
  exact delta_killing ha hf hg ho hL hh (fun _ => le_rfl) (ht.trans hr) w

end Details

end Manuscript

#print axioms Manuscript.Details.diff_bounded
#print axioms Manuscript.Details.window_propagate

