import checks.IntervalWages

noncomputable section
namespace StableHeat.Cut.ShortDip
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Growth.SourceStop (Bounded Endpoint)
open Growth.Sampling.Quadratic (Cutoff)
open ProbabilityTheory Function
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

open Poisson (toll_cont toll_nn κ_zero)
variable (R : Room a τ r)
include R
variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
local notation "Iₜ" => changeAt a d μ ν τ

local notation "Wᶜ" => intervalWage a d μ ν τ r c
local notation "Vᵣ" => volumeMass a d μ ν τ (fun w => τ w+r)

include H

lemma one_rate (hc : 0 ≤ c) (h : t ∈ Ioc (τ ω) (τ ω+r)) (x : ℝ) :
    Budget (nu a) (fun z => Poisson.toll (Wᶜ ω (t,x,z)))
      (c^a * |density a d μ t ω x - density a d ν t ω x|) := by
  have ht : t ∈ Ioc (0:ℝ) 1 := Ioc_subset_Ioc (R.start.mem ω).1 (R.finish ω) h
  simp only [intervalWage,during,ite_eq_left h,wage,income,reward,ite_eq_left ht,
    size_J (zero_lt_one.trans H.ha.1) H.hd.le]
  exact toll_cut H.ha H.hd (density_nn ..) (density_nn ..) hc

lemma fixed_rate (hc : 0 ≤ c) (h : t ∈ Ioc (τ ω) (τ ω+r))
    (hi : Budget volume (fun x => |density a d μ t ω x-density a d ν t ω x|) (Mₜ t ω)) :
    Budget (volume.prod (nu a)) (fun e => Poisson.toll (Wᶜ ω (t,e))) (c^a * Mₜ t ω) := by
  have hm := toll_cont.measurable.comp (wage_aware_on R H c).meas
  have hp := hm.comp (measurable_prodMk_left (x := ω))
  have he := hp.comp (measurable_prodMk_left (x := t))
  exact Budget.prod he (ae_of_all _ fun _ => toll_nn _)
    (hi.scale (rpow_nonneg hc a)) (ae_of_all _ (one_rate R H hc h))

theorem stopped_cost (hc : 0 ≤ c) :
    Budget (coins a) (fun q => Poisson.toll (Wᶜ q.1 q.2)) (c^a*(r*m)) := by
  have hc' := rpow_nonneg hc a
  have hm := toll_cont.measurable.comp (wage_aware_on R H c).meas
  refine Budget.prod (F := fun q : World × Mark => Poisson.toll (Wᶜ q.1 q.2)) hm (ae_of_all _ fun _ => toll_nn _) ((volume_bound R H).scale hc') ?_
  filter_upwards [window_budget R H,space_budget H] with w hw hs
  have hm' := hm.comp (measurable_prodMk_left (x := w))
  refine restricted_marks hm' (fun _ => toll_nn _) (R.start.mem w).1 ?_ (hw.scale hc') ?_
  · intro p hp
    simp only [intervalWage,during,ite_eq_right hp,Poisson.toll,abs_zero,κ_zero]
  have ht := Ioc_subset_Ioc (R.start.mem w).1 (R.finish w)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset ht hs,ae_restrict_mem measurableSet_Ioc]
    with t hi h
  exact fixed_rate R H hc h hi

theorem endpoint_estimate : EndpointEstimate a d μ ν τ r m := by
  intro c hc A hA
  have he := from_action (wage_aware_on R H c) (wage_known_on R d μ ν c)
    (wage_supported R d μ ν c) (stopped_cost R H hc) hA
  have h : (fun w => |centered a (intervalWage a d μ ν τ r c) w|) =ᵐ[base a]
      fun w => c*|Iₜ r w| := by
    filter_upwards [wage_stopped H R hc] with w hw
    rw [intervalWage,hw,abs_mul,abs_of_nonneg hc]
  rw [integral_congr_ae (ae_restrict_of_ae h),integral_const_mul] at he
  exact he

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.stopped_cost
#print axioms StableHeat.Cut.ShortDip.endpoint_estimate

