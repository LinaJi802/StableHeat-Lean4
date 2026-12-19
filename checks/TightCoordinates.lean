import checks.MeasureCoordinates
import StableHeat.Loeb.Tight

noncomputable section
namespace StableHeat.Restart.Space
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open TopologicalSpace
open scoped BoundedContinuousFunction
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
open Loeb (weightAt weightAt_pos weightAt_zero)
variable {v : Atlas} {X : ℕ → FiniteMeasure E}

def no_escape (v : Atlas) := ∀ k : ℕ, ∃ n : ℕ, v.2.2 n < (weightAt k:ℝ)

lemma coordinates_tight (μ : FiniteMeasure E) : no_escape (coordinates μ) := by
  intro k
  have h : (0:ℝ) < weightAt k := by exact_mod_cast weightAt_pos k
  exact ((rem_zero μ).eventually (gt_mem_nhds h)).exists

lemma same_cutoff (h : Tendsto (fun i => coordinates (X i)) atTop (𝓝 v))
    (hv : no_escape v) (k : ℕ) : ∃ n, ∀ i, rem (X i) n ≤ (weightAt k:ℝ) := by
  obtain ⟨m,hm⟩ := hv k
  have hp : Tendsto (fun i => rem (X i) m) atTop (𝓝 (v.2.2 m)) :=
    h.snd_nhds.snd_nhds.apply_nhds m
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hp.eventually (gt_mem_nhds hm))
  have hh : (0:ℝ) < weightAt k := by exact_mod_cast weightAt_pos k
  have he : ∀ᶠ n in atTop, ∀ i ∈ Iio N, rem (X i) n < (weightAt k:ℝ) :=
    (eventually_all_finite (finite_Iio N)).mpr fun i _ =>
      (rem_zero (X i)).eventually (gt_mem_nhds hh)
  obtain ⟨n,hn,hg⟩ := (he.and (eventually_ge_atTop m)).exists
  refine ⟨n,fun i => ?_⟩
  rcases lt_or_ge i N with e|e
  · exact (hn i e).le
  exact ((rem_anti (X i)) hg).trans (hN i e).le

theorem compact (h : Tendsto (fun i => coordinates (X i)) atTop (𝓝 v))
    (hv : no_escape v) : ∃ K : Set (FiniteMeasure E), IsCompact K ∧ ∀ i, X i ∈ K := by
  have ht : Tendsto (fun i => ((X i).mass:ℝ)) atTop (𝓝 v.2.1) := h.snd_nhds.fst_nhds
  obtain ⟨C,hC⟩ := ht.bddAbove_range
  choose n hn using same_cutoff h hv
  let K := fun k => Metric.closedBall (0:E) (n k+1)
  have hk (k) : IsCompact (K k) := isCompact_closedBall ..
  refine ⟨_,isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le
    C.toNNReal weightAt_zero hk (.inl inferInstance),fun i => ⟨?_,fun k => ?_⟩⟩
  · exact NNReal.coe_le_coe.mp ((hC (mem_range_self i)).trans (Real.le_coe_toNNReal _))
  · have hu := (rem_bound (X i) (n k)).trans (hn k i)
    rw [measureReal_def,← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,ENNReal.coe_toReal] at hu
    exact NNReal.coe_le_coe.mp hu

end StableHeat.Restart.Space

#print axioms StableHeat.Restart.Space.same_cutoff
#print axioms StableHeat.Restart.Space.compact

