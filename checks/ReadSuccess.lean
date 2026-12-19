import checks.SuccessEvent

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

lemma translate (x r n y) : surround x r n y = surround 0 r n (y-x) := by
  have hi : Isometry (fun z : ℝ => z-x) := Isometry.of_dist_eq fun a b => by
    simp [Real.dist_eq]
  have he : (fun z : ℝ => z-x) '' cell x r = cell 0 r := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨by linarith only [show x-r/8 ≤ v from hv.1],
        by linarith only [show v ≤ x+r/8 from hv.2]⟩
    · intro hz
      exact ⟨z+x,⟨by linarith only [show 0-r/8 ≤ z from hz.1],
        by linarith only [show z ≤ 0+r/8 from hz.2]⟩,by ring⟩
  have h := Metric.infEDist_image (x := y) (t := cell x r) hi
  rw [he] at h
  change (((1 : ℝ≥0∞) - Metric.infEDist y (cell x r) /
      ENNReal.ofReal ((1:ℝ)/(n+1))).toNNReal : ℝ) =
    (((1 : ℝ≥0∞) - Metric.infEDist (y-x) (cell 0 r) /
      ENNReal.ofReal ((1:ℝ)/(n+1))).toNNReal : ℝ)
  rw [h]

variable {E : Type*} [MeasurableSpace E] {U : E → States} {p : E → ℝ} {V : E → ℝ → States}

lemma mcovered (r : ℝ) (hu : Measurable U) (hp : Measurable p) :
    MeasurableSet {w | covered (p w) r (U w)} := by
  simp only [covered,ofPred_forall]
  refine MeasurableSet.iInter fun n => measurableSet_le
    (((mnet hu).const_mul _).div_const _) ?_
  have hm : Measurable (Function.uncurry (fun w : E => (surround (p w) r n : ℝ → ℝ))) := by
    change Measurable (fun q : E × ℝ => surround (p q.1) r n q.2)
    rw [show (fun q : E × ℝ => surround (p q.1) r n q.2) =
      (fun q : E × ℝ => surround 0 r n (q.2-p q.1)) from funext fun _ => translate ..]
    exact (surround 0 r n).continuous.measurable.comp (measurable_snd.sub (hp.comp measurable_fst))
  exact (Physical.param_eval hu.fst hm).sub (Physical.param_eval hu.snd hm)

lemma mrecorded (H : Target) (j) (hp : Measurable p)
    (hv : ∀ t ≤ horizon j, Measurable (fun e => V e t)) (hj : 1 ≤ j) :
    MeasurableSet {w | recorded H j (p w) (V w)} := by
  simp only [recorded,ofPred_and,ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun q => ?_)
    ((measurableSet_le (mnet (hv _ le_rfl)) measurable_const).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun q => ?_))
  · exact measurableSet_le measurable_const (mnet (hv _ (min_le_left ..)))
  · exact mcovered _ (hv _ ((check_mem (H.range i).1 q).2.trans
      ((H.range i).2.trans (le_trans (by norm_num) (horizon_long hj))))) hp

lemma read (H : Target) (hj : 1 ≤ j) (a d x u) :
    MeasurableSet[flow a (horizon j)] (success H j a d x u) := by
  have hw (s) (hs : s ≤ horizon j) : Measurable[flow a (horizon j)] (evolve a d u s) :=
    ((adapted a d u.1 s).mono ((flow a).mono hs) le_rfl).prodMk
      ((adapted a d u.2 s).mono ((flow a).mono hs) le_rfl)
  let : MeasurableSpace World := flow a (horizon j)
  exact mrecorded H j (V := walk a d u) (measurable_const (a := x)) hw hj

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.mrecorded
#print axioms StableHeat.Cut.Concentration.read

