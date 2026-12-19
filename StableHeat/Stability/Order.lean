import StableHeat.Existence
import StableHeat.Ordered.Twin

/-! The order cone is weakly closed. On the simultaneous limit space the order holds for all times at once. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}


lemma closed_order {ι : Type*} {l : Filter ι} [l.NeBot] {X Y : ι → State}
    (hx : Tendsto X l (𝓝 μ)) (hy : Tendsto Y l (𝓝 ν))
    (ho : ∀ᶠ i in l, (X i : Measure ℝ) ≤ Y i) : (μ : Measure ℝ) ≤ ν := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top (μ : Measure ℝ) A)]
  refine iSup_le fun K => iSup_le fun hs => iSup_le fun hc =>
    le_trans ?_ (measure_mono hs)
  refine le_of_tendsto_of_tendsto (thick_limit hc μ) (thick_limit hc ν) ?_
  refine .of_forall fun n => ENNReal.ofReal_le_ofReal ?_
  let g := thick K n
  have hg (x) : 0 ≤ g x := NNReal.coe_nonneg _
  refine le_of_tendsto_of_tendsto
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hx g)
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hy g) ?_
  filter_upwards [ho] with i hi
  exact integral_mono_measure hi (ae_of_all _ hg) (g.integrable _)

namespace Run
variable (R : Run a μ d) (S : Run a ν d)
include R S

lemma ordered_at (h : (ν : Measure ℝ) ≤ μ) (ht : 0 ≤ t) :
    ∀ᵐ w ∂Q a, (S.state t w : Measure ℝ) ≤ R.state t w := by
  have ho : ∀ᵐ w ∂dist a, (S.X t w : Measure ℝ) ≤ R.X t w := by
    have hu (n) := (regularized R.ha (R.hd n) ν).order μ h
    filter_upwards [R.tracks _ ht,S.tracks _ ht,points hu] with w hr hs hw
    exact closed_order hs hr (hw.mono fun _ hn => hn t)
  filter_upwards [R.version ht,S.version ht,
    (completion_preserves (dist a)).quasiMeasurePreserving.ae ho] with w hr hs hw
  rw [hr,hs]
  exact hw

lemma ordered (h : (ν : Measure ℝ) ≤ μ) :
    ∀ᵐ w ∂Q a, ∀ t ≥ 0, (S.state t w : Measure ℝ) ≤ R.state t w := by
  have ho : ∀ᵐ w ∂Q a, ∀ r : ℚ, 0 ≤ (r:ℝ) → (S.state r w : Measure ℝ) ≤ R.state r w :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun hr => R.ordered_at S h hr
  filter_upwards [ho] with w hw t ht
  obtain ⟨u,hu,hv⟩ := from_above t
  have hi : Tendsto (fun n => (u n:ℝ)) atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv,.of_forall fun n => hu n⟩
  have he := closed_order (((S.pathwise w).isRightContinuous t).tendsto.comp hi)
    (((R.pathwise w).isRightContinuous t).tendsto.comp hi) (by
      filter_upwards with n
      have hp := ht.trans (hu n).le
      simp only [Function.comp_apply,max_eq_left hp]
      exact hw _ hp)
  rwa [max_eq_left ht] at he

theorem twin (h : (ν : Measure ℝ) ≤ μ) :
    Growth.Twin (rain a) μ ν R.state S.state R.field S.field :=
  ⟨R.ha,R.solution.segment 1,S.solution.segment 1,(R.ordered S h).mono fun _ hw t ht => hw t ht.1⟩

end Run
end StableHeat.Joint
