import StableHeat.Recode.Past
import StableHeat.Picard.State

/-! Joint Borel dependence on the cutoff, the initial measure, the driving measure, time and space. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}

open SPDE Cut
open Cloud (World)
variable {S : Type*} [MeasurableSpace S] {d r x : S → ℝ} {μ : S → State} {w : S → World}
  {p : S → Mark}

lemma msurvival (a) (hd : Measurable d) (hr : Measurable r) :
    Measurable fun i => survival a (d i) (r i) := by
  unfold survival kill
  fun_prop

lemma mpropagate (a) (hd : Measurable d) (hr : Measurable r) (hx : Measurable x)
    (hp : Measurable p) :
    Measurable fun i => carry a (d i) (r i) (x i) (p i) := by
  unfold carry
  refine Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) hp.fst).inter
    (measurableSet_lt hp.fst hr)) ((msurvival a hd (hr.sub hp.fst)).mul ?_) measurable_const
  unfold heatTest Heat.K
  fun_prop

lemma miterate (a n) (hd : Measurable d) (hm : Measurable μ) (hw : Measurable w)
    (hr : Measurable r) (hx : Measurable x) :
    Measurable fun i => iterate a (d i) (μ i) n (w i) (r i) (x i) := by
  induction n generalizing S with
  | zero => exact measurable_const (a := (0:ℝ≥0∞))
  | succ n ih =>
    have h : Measurable fun i => seed a (d i) (μ i) (r i) (x i) :=
      Measurable.ite (measurableSet_lt measurable_const hr)
        ((msurvival a hd hr).mul (Physical.mM hm hr hx).ennreal_ofReal) measurable_const
    simp only [iterate,Cut.action]
    apply h.add
    apply Cloud.mN hw
    change Measurable (fun q : S × Mark => carry a (d q.1) (r q.1) (x q.1) q.2 *
      pay a (d q.1) (iterate a (d q.1) (μ q.1) n) (w q.1) q.2)
    refine (mpropagate a (hd.comp measurable_fst) (hr.comp measurable_fst)
      (hx.comp measurable_fst) measurable_snd).mul ?_
    have hv : Measurable fun q : S × Mark =>
        iterate a (d q.1) (μ q.1) n (w q.1) q.2.1 q.2.2.1 :=
      ih (hd.comp measurable_fst) (hm.comp measurable_fst) (hw.comp measurable_fst)
        measurable_snd.fst measurable_snd.snd.fst
    unfold pay jump; fun_prop

lemma mlimit_all (a) (hd : Measurable d) (hm : Measurable μ) (hw : Measurable w)
    (hr : Measurable r) (hx : Measurable x) :
    Measurable fun i => Cut.limit a (d i) (μ i) (w i) (r i) (x i) :=
  Measurable.iSup fun n => miterate a n hd hm hw hr hx

lemma mresponse_all (a) (hd : Measurable d) (hm : Measurable μ) (hw : Measurable w)
    (hr : Measurable r) (hp : Measurable p) :
    Measurable fun i => response a (d i) (μ i) (r i) (w i) (p i) := by
  refine Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) hp.fst).inter
    (measurableSet_le hp.fst hr)) ?_ measurable_const
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hl := mlimit_all a hd hm hw hp.fst hp.snd.fst
  simp only [smul_apply,smul_eq_mul]
  refine (Measurable.mul ?_ (msurvival a hd (hr.sub hp.fst))).mul
    ((Measure.measurable_coe hB).comp (mdiffuse (hr.sub hp.fst) (matom.comp hp.snd.fst)))
  unfold bill pay jump; fun_prop

lemma mstate_all (a) (hd : Measurable d) (hm : Measurable μ) (hw : Measurable w)
    (hr : Measurable r) :
    Measurable fun i => Cut.state a (d i) (μ i) (r i) (w i) := by
  apply mtrimState.comp
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [rawState_apply _ _ _ _ _ hB,Cut.first,smul_apply,smul_eq_mul]
  exact ((msurvival a hd hr).mul ((Measure.measurable_coe hB).comp (mdiffuse hr hm))).add
    (Cloud.mN hw (F := fun i p => response a (d i) (μ i) (r i) (w i) p B)
      ((Measure.measurable_coe hB).comp (mresponse_all a (hd.comp measurable_fst)
        (hm.comp measurable_fst) (hw.comp measurable_fst) (hr.comp measurable_fst)
          measurable_snd)))

def buildState (a d : ℝ) (μ : State) (ν : Measure Mark) (t : ℝ) : State :=
  Cut.state a d μ t (Cloud.bins a ν)

def buildDensity (a d : ℝ) (μ : State) (ν : Measure Mark) (t x : ℝ) : ℝ :=
  Cut.density a d μ t (Cloud.bins a ν) x

theorem measurable_build (a : ℝ) :
    Measurable (fun p : ℝ × State × Measure Mark × ℝ =>
      buildState a p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    Measurable (fun p : ℝ × State × Measure Mark × ℝ × ℝ =>
      buildDensity a p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
  ⟨mstate_all _ measurable_fst measurable_snd.fst
    ((Cloud.mbins _).comp measurable_snd.snd.fst) measurable_snd.snd.snd,
   (mlimit_all _ measurable_fst measurable_snd.fst
    ((Cloud.mbins _).comp measurable_snd.snd.fst)
    measurable_snd.snd.snd.fst measurable_snd.snd.snd.snd).ennreal_toReal⟩

end StableHeat.Counting

