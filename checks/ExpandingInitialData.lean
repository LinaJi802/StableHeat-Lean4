import StableHeat.SPDE.Borel
import StableHeat.Heat.PointLimit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n k : ℕ}

def panelData (f : ℝ → ℝ) (n : ℕ) := (Icc (-(n:ℝ)) n).indicator f

lemma panel_le (hf : Data f) (n x) : panelData f n x ≤ f x := by
  by_cases h : x ∈ Icc (-(n:ℝ)) n
  · simp [panelData,h]
  simpa [panelData,h] using hf.nn x

lemma panel_data (hf : Data f) (n) : Data (panelData f n) := by
  obtain ⟨B,hb⟩ := hf.bound
  have hp (x : ℝ) : 0 ≤ panelData f n x := indicator_nonneg (fun _ _ => hf.nn _) _
  refine ⟨⟨hf.meas.indicator measurableSet_Icc,B,fun x => ?_⟩,hp⟩
  rw [abs_of_nonneg (hp x)]
  exact (panel_le hf n x).trans ((le_abs_self _).trans (hb x))

lemma panel_mono (hf : Data f) (hn : n ≤ k) (x) : panelData f n x ≤ panelData f k x := by
  by_cases h : x ∈ Icc (-(n:ℝ)) n
  · have h' := Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hn)) (Nat.cast_le.mpr hn) h
    simp only [panelData,indicator_of_mem h,indicator_of_mem h',le_refl]
  rw [panelData,indicator_of_notMem h]
  exact (panel_data hf k).nn x

theorem panel_limit (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (t x) :
    Monotone (fun n => functionV a (panelData f n) t x) ∧
    (∀ n, functionV a (panelData f n) t x ≤ Heat.P t f x) ∧
    Tendsto (fun n => functionV a (panelData f n) t x) atTop (𝓝 (functionV a f t x)) := by
  refine ⟨fun _ _ h => (panel_data hf _).ordered (panel_data hf _) ha (panel_mono hf h) t x,
    fun n => ((panel_data hf n).ordered hf ha (panel_le hf n) t x).trans (hf.le ha t x),?_⟩
  obtain ⟨B,hb⟩ := hf.bound
  apply Heat.Data.limit (B := B) ha (panel_data hf) hf
  · intro n y
    rw [abs_of_nonneg ((panel_data hf n).nn y)]
    exact (panel_le hf n y).trans ((le_abs_self _).trans (hb y))
  intro y
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |y|)] with n hn
  exact (indicator_of_mem (abs_le.mp hn : y ∈ Icc (-(n:ℝ)) n) f).symm

end Details

end Manuscript

#print axioms Manuscript.Details.panel_le
#print axioms Manuscript.Details.panel_data
#print axioms Manuscript.Details.panel_mono
#print axioms Manuscript.Details.panel_limit

