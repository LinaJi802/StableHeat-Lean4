import checks.RecordNoise
import checks.ConditionalPair

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
open Counting
variable [IsProbabilityMeasure P] {I : Type*} [MeasurableSpace I] {B : Ω → I}

def branch (N : Noise a P ℱ) (X Y : Path Ω) (B : Ω → I) :=
  condDistrib (encode N X Y) B P

instance (N : Noise a P ℱ) (X Y : Path Ω) (B : Ω → I) (i : I) :
    IsProbabilityMeasure (branch N X Y B i) := by unfold branch; infer_instance

lemma future_free (N : Noise a P ℱ) (hx : Observed ℱ X) (hy : Observed ℱ Y)
    (hb : Measurable[ℱ 0] B) (hs : 0 ≤ s) :
    IndepFun (fun w => (B w,past s (encode N X Y w))) (future s ∘ encode N X Y) P := by
  have hm := (hb.mono (ℱ.mono hs) le_rfl).prodMk (past_encode N hx hy hs)
  refine IndepFun.congr (g := layers a ∘ later s ∘ N.N) ?_ EventuallyEq.rfl
    (encode_future N X Y s).symm
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro C D hC hD
  have he := independent_future N hs
  rw [Indep_iff] at he
  exact he _ _ (hm hC)
    (MeasurableSpace.measurableSet_comap.mpr ⟨_,mlayers a hD,rfl⟩)

def factorized (a s : ℝ) (Q : Measure Record) :=
  Q.map (fun R => (past s R, future s R)) =
    (Q.map (past s)).prod ((Cloud.base a).map (layers a ∘ later s ∘ Cloud.N))

theorem factorized_ae (N : Noise a P ℱ) (hx : Observed ℱ X) (hy : Observed ℱ Y)
    (hb : Measurable[ℱ 0] B) (hs : 0 ≤ s) :
    ∀ᵐ i ∂P.map B, factorized a s (branch N X Y B i) := by
  have he := conditional_pair (hb.mono (ℱ.le _) le_rfl) (mencode N hx hy) (mpast s)
    (mfuture s) (future_free N hx hy hb hs)
  have hr : P.map (future s ∘ encode N X Y) =
      (Cloud.base a).map (layers a ∘ later s ∘ Cloud.N) := by
    rw [Measure.map_congr (encode_future N X Y s)]
    rw [← comp_assoc,←Measure.map_map ((mlayers a).comp (later_meas s)) (noise_meas N),
      noise_shared N,shared,Measure.map_map ((mlayers a).comp (later_meas s)) cloud_meas,comp_assoc]
  simp only [hr] at he
  exact he

end StableHeat.Restart

#print axioms StableHeat.Restart.future_free
#print axioms StableHeat.Restart.factorized_ae

