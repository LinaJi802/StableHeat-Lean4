import checks.BadEventMass
import StableHeat.Recode.Bins

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
open Function (uncurry)
variable {U : Rule} {c : Coins} {p q : Mark} {ω : World} {S : Finset Mark}
  {E : Type*} [MeasurableSpace E] {W : E → World} {g : E → Coins} {P : E → Mark}

def layers : Filtration ℕ (inferInstance : MeasurableSpace World) where
  seq := fun n => MeasurableSpace.comap (restrictNoise (grid n)) inferInstance
  mono' := by
    intro n m h
    apply Measurable.comap_le
    let R := fun ν : Measure Mark => ν.restrict (visible (grid n))
    have hr : Measurable R := by
      apply Measure.measurable_of_measurable_coe
      intro A hA
      simp only [R,Measure.restrict_apply hA]
      exact Measure.measurable_coe (hA.inter (visible_meas _))
    have he : restrictNoise (grid n) = R ∘ restrictNoise (grid m) := by
      funext w
      exact (Measure.restrict_restrict_of_subset (fun _ hp => (grid_anti h).trans hp)).symm
    rw [he]
    exact hr.comp (Measurable.of_comap_le le_rfl)
  le' := fun n => (mrestrictNoise _).comap_le

lemma visible_mono : Monotone fun n => visible (grid n) :=
  fun _ _ h _ hp => (grid_anti h).trans hp
lemma visible_union : (⋃ n, visible (grid n)) = {p : Mark | 0 < p.2.2} := by
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨n,hn⟩
    exact (grid_pos n).trans_le hn
  intro hp
  obtain ⟨n,hn⟩ := (Mix.grid_lim.eventually (gt_mem_nhds (show 0 < p.2.2 from hp))).exists
  exact ⟨n,le_of_lt hn⟩

def positiveNoise (w : World) := (N w).restrict {p | 0 < p.2.2}

lemma positive_layer : Measurable[⨆ n, layers n] positiveNoise := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hm n : Measurable[⨆ i, layers i] (fun w => restrictNoise (grid n) w A) :=
    (Measure.measurable_coe hA).comp (Measurable.of_comap_le (le_iSup layers n))
  refine @measurable_of_tendsto_metrizable _ _ (⨆ i, layers i) _ _ _ _
    (fun n w => restrictNoise (grid n) w A) (fun w => positiveNoise w A) hm (tendsto_pi_nhds.mpr ?_)
  intro w
  have h : Monotone (fun n => A ∩ visible (grid n)) :=
    fun _ _ he => inter_subset_inter_right _ (visible_mono he)
  have ht := tendsto_measure_iUnion_atTop (μ := N w) h
  rw [← inter_iUnion,visible_union] at ht
  simpa only [positiveNoise,restrictNoise,Measure.restrict_apply hA,Function.comp_def] using ht

lemma positive_same (a) : positiveNoise =ᵐ[base a] N := by
  filter_upwards [Cloud.support a] with w hw
  exact Measure.restrict_eq_self_of_ae_mem (hw.mono fun _ hp => hp.2)

def fromNoise (a : ℝ) (F : World → ℝ) := F ∘ bins a ∘ positiveNoise

/-- Every measurable observable has a version measurable in the increasing
join of the large-mark σ-algebras. This includes the Poisson bin labels. -/
theorem reconstructed (a : ℝ) {F : World → ℝ} (hf : Measurable F) :
    StronglyMeasurable[⨆ n, layers n] (fromNoise a F) ∧ fromNoise a F =ᵐ[base a] F := by
  refine ⟨(hf.comp ((mbins _).comp positive_layer)).stronglyMeasurable,?_⟩
  filter_upwards [positive_same a,Counting.decode a] with w hw he
  exact congrArg F ((congrArg (bins a) hw).trans he)

lemma factors {F : World → ℝ} (hf : StronglyMeasurable[layers n] F) : known (grid n) F := by
  have hh : Measurable[MeasurableSpace.comap (restrictNoise (grid n)) inferInstance] F :=
    hf.measurable
  obtain ⟨f,_,rfl⟩ := hh.exists_eq_measurable_comp
  exact fun _ _ he => congrArg f he

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.positive_layer
#print axioms StableHeat.Cut.Concentration.reconstructed
#print axioms StableHeat.Cut.Concentration.factors

