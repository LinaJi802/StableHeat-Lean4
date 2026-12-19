import checks.InitialEvent
import checks.SamplingGain
import StableHeat.Steps.Mean

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
variable {j : Side} {Q : Measure Record} {Z : Ω → Record}
open Side Growth
variable {A : Set Ω} {b d' L R K : ℝ}

def weighted (X Y : Path Ω) (b s t : ℝ) (w : Ω) :=
  capital X Y t w * gainStep X Y b s t w

def result (b : ℝ) := weighted high.trace low.trace b 0 1

lemma mresult (b) : Measurable (result b) := by
  have hm (t) : Measurable (capital high.trace low.trace t) :=
    (mass_cont.measurable.comp (high.mtrace t)).sub (mass_cont.measurable.comp (low.mtrace t))
  exact (hm 1).mul ((capped_meas b).comp ((hm 0).prodMk (hm 1)))

structure Admissible (d R : ℝ) (μ η : State) : Prop where
  positive : 0 < mass μ - mass η
  small : mass μ - mass η ≤ d
  background : eval η (Growth.window (1/32) 1 0) ≤ R
  spread : second μ η (mass μ - mass η) R

structure IntervalRule (a R L b d : ℝ) : Prop where
  bound : 0 < b
  small : 0 < d
  gain : ∀ {Q : Measure Record} [IsProbabilityMeasure Q] {μ η : State},
    Conditioned a Q μ η → Admissible d R μ η →
    L * (mass μ - mass η) ≤ ∫ r, result b r ∂Q

theorem interval_rule (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (R L : ℝ) :
    ∃ b d, IntervalRule a R L b d := by
  obtain ⟨K,hk,d,hd,h⟩ := Sampling.one_interval_verified.{0} ha hp R L
  refine ⟨K+1,d,add_pos hk one_pos,hd,?_⟩
  intro Q hQ μ η H h₀
  let q : Share H.twin (mass μ - mass η) := ⟨h₀.positive,rfl⟩
  have hg := (h q h₀.small h₀.background h₀.spread).2.2
  let F := gainStep (high.live Q) (low.live Q) (K+1) 0 1
  have he : L < ∫ w, F w ∂shifted Q.completion (high.live Q) (low.live Q) (mass μ - mass η) := by
    refine hg.trans_eq (integral_congr_ae ?_)
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le q.cap0] with w hw
    change min _ _ = capped _ (capital _ _ 0 w) _
    rw [hw]
    rfl
  rw [q.expect ⟨zero_le_one,le_rfl⟩ (H.twin.gain_read le_rfl zero_le_one (K+1)),
    lt_div_iff₀ q.positive] at he
  have hi := completion_integral Q (mresult (K+1)) MeasurableSet.univ
  rw [preimage_univ,setIntegral_univ,setIntegral_univ] at hi
  exact he.le.trans_eq hi

end StableHeat.Restart

#print axioms StableHeat.Restart.mresult
#print axioms StableHeat.Restart.interval_rule

