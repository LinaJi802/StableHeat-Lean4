import StableHeat.Picard.Flow

/-! The post-jump measure. Integration against the configuration gives a measurable formula on the entire canonical space. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

def first (a d : ℝ) (μ : State) (t : ℝ) := survival a d t • diffuse t μ
def response (a d : ℝ) (μ : State) (t : ℝ) (ω : World) (p : Mark) : Measure ℝ :=
  if p.1 ∈ Ioc 0 t then (bill a d μ ω p * survival a d (t-p.1)) •
    diffuse (t-p.1) (atom p.2.1) else 0
def rawState (a d : ℝ) (μ : State) (t : ℝ) (ω : World) : Measure ℝ :=
  first a d μ t + (N ω).bind (response a d μ t ω)
def trimState (η : Measure ℝ) : State :=
  ⟨if η univ < ∞ then η else 0, ⟨by split <;> simp_all⟩⟩
def state (a d : ℝ) (μ : State) : Path World := fun t ω => trimState (rawState a d μ t ω)

lemma trimState_eq (η : Measure ℝ) (hf : η univ < ∞) :
    (trimState η : Measure ℝ) = η := ite_eq_left hf

lemma mtrimState : Measurable trimState :=
  (Measurable.ite (measurableSet_lt (Measure.measurable_coe MeasurableSet.univ)
    measurable_const) measurable_id' measurable_const).subtype_mk

variable {S : Type*} [MeasurableSpace S] {r : S → ℝ} {w : S → World} {u : S → Mark}
lemma mresponse (a d μ) (ht : Measurable r) (ho : Measurable w) (hp : Measurable u) :
    Measurable fun i => response a d μ (r i) (w i) (u i) := by
  refine Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) hp.fst).inter
    (measurableSet_le hp.fst ht)) ?_ measurable_const
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [smul_apply,smul_eq_mul]
  exact ((mbill a d μ ho hp).mul (by unfold survival; fun_prop)).mul
    ((Measure.measurable_coe hA).comp (mdiffuse (ht.sub hp.fst) (matom.comp hp.snd.fst)))

lemma rawState_apply (a d μ t ω) {A} (hA : MeasurableSet A) :
    rawState a d μ t ω A = first a d μ t A + ∫⁻ p, response a d μ t ω p A ∂N ω := by
  rw [rawState,add_apply,Measure.bind_apply hA
    (mresponse a d μ measurable_const measurable_const measurable_id').aemeasurable]

lemma mstate (a d μ) (ht : Measurable r) (ho : Measurable w) :
    Measurable fun i => state a d μ (r i) (w i) := by
  apply mtrimState.comp
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [rawState_apply _ _ _ _ _ hA, first,smul_apply,smul_eq_mul]
  exact Measurable.add ((show Measurable fun i => survival a d (r i) by
    unfold survival; fun_prop).mul ((Measure.measurable_coe hA).comp
      (mdiffuse ht measurable_const))) (mN ho (F := fun i p => response a d μ (r i) (w i) p A)
        ((Measure.measurable_coe hA).comp (mresponse a d μ (ht.comp measurable_fst)
          (ho.comp measurable_fst) measurable_snd)))

lemma state_before (a d μ t ω p) (hp : t < p.1) :
    state a d μ t (mark a ω p) = state a d μ t ω := by
  apply congrArg trimState
  ext A hA
  rw [rawState_apply _ _ _ _ _ hA,rawState_apply _ _ _ _ _ hA,mark,add_N,
    lintegral_add_measure,lintegral_dirac]
  have he : response a d μ t (add (intensity a) ω p) p = 0 := ite_eq_right fun h => hp.not_ge h.2
  rw [he,FunLike.coe_zero,Pi.zero_apply,add_zero]
  congr 1
  apply lintegral_congr
  intro q
  by_cases hq : q.1 ∈ Ioc 0 t
  · rw [response,response,ite_eq_left hq,ite_eq_left hq,bill,pay,
      show add (intensity a) ω p = mark a ω p by rfl,limit_before _ _ _ _ _ _ p (hq.2.trans hp.le)]
    rfl
  · simp [response,hq]

lemma adapted (a d μ t) : Measurable[flow a t] (state a d μ t) :=
  past_map (mstate a d μ measurable_const measurable_id') (state_before a d μ t)

end StableHeat.Cut
