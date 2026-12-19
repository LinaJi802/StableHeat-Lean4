import StableHeat.Restart.State

/-! Joint measurability in the initial measure, configuration, observation time, and location. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}


variable {E : Type*} [MeasurableSpace E] {m : E → State} {v u : E → ℝ}
  {w : E → World} {q : E → Mark}

lemma miter_of (a d n) (hm : Measurable m) (hw : Measurable w) (ht : Measurable v) (hx : Measurable u) :
    Measurable (fun i => iterate a d (m i) n (w i) (v i) (u i)) := by
  induction n generalizing E with
  | zero => exact measurable_const (a := (0:ℝ≥0∞))
  | succ n ih =>
    refine Measurable.add (Measurable.ite (measurableSet_lt measurable_const ht)
      (Measurable.mul (by unfold survival; fun_prop) (Physical.mM hm ht hx).ennreal_ofReal)
      measurable_const) (mN hw (F := fun i p => carry a d (v i) (u i) p *
      pay a d (iterate a d (m i) n) (w i) p) ?_)
    exact (mcarry _ _ (ht.comp measurable_fst) (hx.comp measurable_fst) measurable_snd).mul
      (mjump _ _ measurable_snd.snd.snd (ih (hm.comp measurable_fst) (hw.comp measurable_fst)
        measurable_snd.fst measurable_snd.snd.fst))

lemma mlimit_of (a d) (hm : Measurable m) (hw : Measurable w) (ht : Measurable v) (hx : Measurable u) :
    Measurable (fun i => limit a d (m i) (w i) (v i) (u i)) :=
  Measurable.iSup fun n => miter_of _ _ n hm hw ht hx

lemma mbill_of (a d) (hm : Measurable m) (hw : Measurable w) (hq : Measurable q) :
    Measurable fun i => bill a d (m i) (w i) (q i) :=
  mjump _ _ hq.snd.snd (mlimit_of _ _ hm hw hq.fst hq.snd.fst)

lemma mresponse_of (a d) (hm : Measurable m) (ht : Measurable v) (ho : Measurable w) (hp : Measurable q) :
    Measurable fun i => response a d (m i) (v i) (w i) (q i) := by
  refine Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) hp.fst).inter
    (measurableSet_le hp.fst ht)) ?_ measurable_const
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [smul_apply,smul_eq_mul]
  exact ((mbill_of a d hm ho hp).mul (by unfold survival; fun_prop)).mul
    ((Measure.measurable_coe hA).comp (mdiffuse (ht.sub hp.fst) (matom.comp hp.snd.fst)))

lemma mstate_of (a d) (hm : Measurable m) (ht : Measurable v) (ho : Measurable w) :
    Measurable fun i => state a d (m i) (v i) (w i) := by
  apply mtrimState.comp
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [rawState_apply _ _ _ _ _ hA, first,smul_apply,smul_eq_mul]
  exact Measurable.add ((show Measurable fun i => survival a d (v i) by
    unfold survival; fun_prop).mul ((Measure.measurable_coe hA).comp
      (mdiffuse ht hm))) (mN ho (F := fun i p => response a d (m i) (v i) (w i) p A)
        ((Measure.measurable_coe hA).comp (mresponse_of a d (hm.comp measurable_fst)
          (ht.comp measurable_fst) (ho.comp measurable_fst) measurable_snd)))

end StableHeat.Cut
