import checks.FirstContact

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! A literal integral form of (4.8); a cutoff before the starting time
has zero accumulated mass. E is the minimum of the horizon and mass exit. -/
variable {E : ℝ} {K R : ℝ → ℝ}

def running (l E : ℝ) (K : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Ioc (l/2) (min s E), K t

lemma continuous_running (hi : IntegrableOn K (Ioc (l/2) E)) :
    Continuous (running l E K) := by
  let f := (Ioc (l/2) E).indicator K
  have hf : Integrable f := hi.integrable_indicator measurableSet_Ioc
  have ht : Continuous (fun t => ∫ x in l/2..max (l/2) t, f x) :=
    (intervalIntegral.continuous_primitive
      (fun _ _ => hf.intervalIntegrable) (l/2)).comp (continuous_const.max continuous_id)
  have he : (fun t => ∫ x in l/2..max (l/2) t, f x) = running l E K := by
    ext t
    simp only [running,f,intervalIntegral.integral_of_le (le_max_left _ _),
      setIntegral_indicator measurableSet_Ioc]
    apply setIntegral_congr_set
    filter_upwards with x
    simp only [mem_inter_iff,mem_Ioc,le_max_iff,le_min_iff]
    constructor
    · rintro ⟨⟨hx,hx'|hx'⟩,_,hxe⟩
      · exact (hx.not_ge hx').elim
      exact ⟨hx,hx',hxe⟩
    · rintro ⟨hx,hx',hxe⟩
      exact ⟨⟨hx,Or.inr hx'⟩,hx,hxe⟩
  exact he ▸ ht

def omega (l E : ℝ) (K R : ℝ → ℝ) := stopped l E (running l E K) R

structure LogPath (l E : ℝ) (K R : ℝ → ℝ) : Prop where
  large : 0 < l
  bound : 0 ≤ E
  quiet : ∀ s ≤ l/2, R s = 0
  regular : IntegrableOn K (Ioc (l/2) E)
  right : ∀ s ∈ Ico (l/2) E, ContinuousWithinAt R (Ici s) s
  down : ∀ s ∈ Ioc (l/2) E, ∃ r, Tendsto R (𝓝[<] s) (𝓝 r) ∧ R s ≤ r

namespace LogPath
variable (H : LogPath l E K R)
include H

lemma rule : StartRule l E (running l E K) R := by
  refine ⟨H.large,H.bound,fun s hs => ⟨?_,H.quiet s hs⟩,continuous_running H.regular,H.right,H.down⟩
  simp only [running,Ioc_eq_empty_of_le ((min_le_left _ _).trans hs),setIntegral_empty]

theorem gstops :
    let τ := omega l E K R
    (τ ∈ Icc 0 E) ∧
    (∀ t ∈ Ico (l/2) τ, (∫ s in Ioc (l/2) t, K s) < 9*t ∧ R t < t/4) ∧
    (∀ t ∈ Icc 0 τ, (∫ s in Ioc (l/2) t, K s) ≤ 9*t ∧ exp (R t) ≤ exp (t/4)) ∧
    (τ < E → l/2 < τ ∧ ((∫ s in Ioc (l/2) τ, K s) = 9*τ ∨ R τ = τ/4)) := by
  let τ := omega l E K R
  have hm : τ ≤ E := H.rule.range.2
  refine ⟨H.rule.range,?_,?_,?_⟩
  · intro t ht
    simpa only [running,min_eq_left (ht.2.le.trans hm)] using H.rule.before ht
  · intro t ht
    simpa only [running,min_eq_left (ht.2.trans hm),exp_le_exp] using H.rule.cap ht
  intro hτ
  change stopped l E (running l E K) R ≤ E at hm
  simpa only [omega,running,min_eq_left hm] using H.rule.contact hτ

end LogPath

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.continuous_running
#print axioms StableHeat.Growth.Sampling.LogPath.gstops

