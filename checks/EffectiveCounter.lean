import checks.EffectiveArrival

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Levy Cut Cloud
variable {a d v u x y z r t b s T R C : ℝ} {μ η : SPDE.State} {n k : ℕ}
  {ω : World} {p : Mark}

def hitMark (a d T s _y z : ℝ) (v : ℝ≥0∞) :=
  if s ∈ Ioc 0 T ∧ 0 < Cut.jump a d z v then (1:ℝ≥0∞) else 0

def gatedCount (a d T : ℝ) (μ : SPDE.State) (n : ℕ) (ω : World) :=
  ∫⁻ p, hitMark a d T p.1 p.2.1 p.2.2 (gateLimit a d μ n ω p.1 p.2.1) ∂Cloud.N ω

lemma hitMark_meas (a d T) :
    Measurable (fun q : Mark × ℝ≥0∞ => hitMark a d T q.1.1 q.1.2.1 q.1.2.2 q.2) :=
  Measurable.ite ((measurable_fst.fst measurableSet_Ioc).inter
    (measurableSet_lt (measurable_const (a := (0:ℝ≥0∞))) (mjump a d measurable_fst.snd.snd
      measurable_snd))) measurable_const measurable_const

lemma stopped_ge (h : Cut.Good a d μ ω) (hh : liveStop a d μ n ω ≤ T) :
    (n:ℝ≥0∞) ≤ gatedCount a d T μ n ω := by
  obtain ⟨t,ht,he,hn⟩ := arrival_time h hh
  have hb : (n:ℝ≥0∞) ≤ liveCount a d μ t ω := by rw [liveCount_card h]; exact_mod_cast hn
  have hm : MeasurableSet (Cut.live a d t μ ω) :=
    (measurable_const.prodMk measurable_id') (mlive a d t μ)
  rw [liveCount,← lintegral_indicator_one hm] at hb
  refine hb.trans (lintegral_mono fun p => ?_)
  by_cases hp : p ∈ Cut.live a d t μ ω
  · have ht' : p.1 ∈ Ioc 0 T := ⟨hp.1.1,hp.1.2.trans ht⟩
    have hl : (p.1:WithTop ℝ) ≤ liveStop a d μ n ω :=
      (WithTop.coe_le_coe.mpr hp.1.2).trans_eq he.symm
    rw [indicator_of_mem hp,gateLimit,ite_eq_left hl,hitMark,ite_eq_left ⟨ht',hp.2⟩]
    exact le_rfl
  · rw [indicator_of_notMem hp]
    exact zero_le

theorem stopped_probability (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (T : ℝ) (n : ℕ) :
    (n:ℝ≥0∞) * base a {ω | liveStop a d μ n ω ≤ T} ≤
      ∫⁻ ω, gatedCount a d T μ n ω ∂base a := by
  have hm := (flow a).le T _ ((liveStop_stopping a d μ n).measurableSet_le T)
  rw [← setLIntegral_const,← lintegral_indicator hm]
  apply lintegral_mono_ae
  filter_upwards [Cut.good ha hd μ] with ω h
  by_cases hh : liveStop a d μ n ω ≤ T
  · rw [indicator_of_mem hh]
    exact stopped_ge h hh
  · rw [indicator_of_notMem hh]
    exact zero_le

end Details

end Manuscript

#print axioms Manuscript.Details.hitMark_meas
#print axioms Manuscript.Details.stopped_ge
#print axioms Manuscript.Details.stopped_probability

