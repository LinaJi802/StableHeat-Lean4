import checks.FutureFree

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
open Counting
variable {Q : Measure Record} {A : Set Record} {f : Mark → ℝ}

lemma cloud_decode (a s : ℝ) :
    joinLayers ∘ layers a ∘ later s ∘ Cloud.N =ᵐ[Cloud.base a] later s ∘ Cloud.N := by
  have hp : ∀ᵐ w ∂Cloud.base a, locallyFinite a (Cloud.N w) :=
    ae_all_iff.mpr fun n => Cloud.finite_count _ (mpart a n) (finite_part a n)
  filter_upwards [hp] with w hw
  change joinLayers (layers a (later s (Cloud.N w))) = later s (Cloud.N w)
  unfold later
  rw [←truncate_layers hw (after_meas s),joined (after_meas s),layers_recover hw]

lemma factorized.conditional (h : factorized a s Q) (hA : MeasurableSet[history s] A) :
    (Q.restrict A).map (later s ∘ marks) = Q A • (Cloud.base a).map (later s ∘ Cloud.N) := by
  obtain ⟨D,hD,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  have he : (Q.restrict (past s ⁻¹' D)).map (future s) =
      Q (past s ⁻¹' D) • (Cloud.base a).map (layers a ∘ later s ∘ Cloud.N) := by
    ext W hW
    rw [Measure.map_apply (mfuture s) hW,Measure.restrict_apply (mfuture s hW),
      inter_comm,smul_apply,smul_eq_mul]
    have hp := congrArg (fun ν : Measure (Record × Layers) => ν (D ×ˢ W)) h
    rw [Measure.map_apply ((mpast s).prodMk (mfuture s)) (hD.prod hW),mk_preimage_prod,
      Measure.prod_prod,Measure.map_apply (mpast s) hD] at hp
    exact hp
  have hr := congrArg (fun ν => Measure.map joinLayers ν) he
  rw [Measure.map_map mjoin (mfuture s),Measure.map_smul,
    Measure.map_map mjoin ((mlayers a).comp ((later_meas s).comp cloud_meas)),
    Measure.map_congr (cloud_decode a s),
    show joinLayers ∘ future s = later s ∘ marks from funext (join_future s)] at hr
  · exact hr
  · exact mjoin.aemeasurable

lemma factorized.read (h : factorized a s Q) (hf : Slab a s t f)
    (hA : MeasurableSet[history s] A) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ R in A, g (raw marks f R) ∂Q) =
      Q.real A * ∫ w, g (raw Cloud.N f w) ∂Cloud.base a := by
  have hi := congrArg
    (fun ν : Measure (Measure Mark) => ∫ μ, g (Counting.read f μ) ∂ν) (h.conditional hA)
  have hm : Measurable (fun μ => g (Counting.read f μ)) := hg.comp (mread hf.meas)
  simp only [integral_smul_measure,
    integral_map ((later_meas s).comp mmarks).aemeasurable hm.aestronglyMeasurable,
    integral_map ((later_meas s).comp cloud_meas).aemeasurable hm.aestronglyMeasurable,
    comp_apply,read_later hf,smul_eq_mul] at hi
  exact hi

end StableHeat.Restart

#print axioms StableHeat.Restart.cloud_decode
#print axioms StableHeat.Restart.factorized.conditional
#print axioms StableHeat.Restart.factorized.read

