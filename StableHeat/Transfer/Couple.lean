import StableHeat.Stability.Tracks
import StableHeat.Stability.Order
import StableHeat.Multi

/-! The mass difference of a cutoff pair and its change of probability measure. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}


abbrev excess (a d : ℝ) (μ ν : State) := capital (state a d μ) (state a d ν)
abbrev biased (a d : ℝ) (μ ν : State) (m : ℝ) := shifted (base a) (state a d μ) (state a d ν) m

structure Couple (a d : ℝ) (μ ν : State) (m : ℝ) : Prop where
  ha : a ∈ Ioo (1:ℝ) 2
  hd : 0 < d
  order : (ν : Measure ℝ) ≤ μ
  pos : 0 < m
  init : mass μ - mass ν = m

lemma pin_place (ν x) (hm : 0 ≤ m) : Pin (place ν x m) ν m x := by
  intro f hf
  rw [difference,place_eval _ _ hm hf.toBB,add_sub_cancel_left]

lemma couple_place (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (ν x) (hm : 0 < m) :
    Couple a d (place ν x m) ν m :=
  ⟨ha,hd,place_le ν x m,hm,(pin_place ν x hm.le).mass_eq⟩

lemma excess_meas (a d μ ν t) : Measurable[flow a t] (excess a d μ ν t) :=
  (mass_meas.comp (adapted _ _ _ _)).sub (mass_meas.comp (adapted _ _ _ _))

lemma mexcess (a d μ ν t) : Measurable (excess a d μ ν t) :=
  (excess_meas _ _ _ _ _).mono ((flow a).le _) le_rfl

lemma mass_set (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hA : MeasurableSet[flow a s] A) :
    (∫ ω in A, mass (state a d μ t ω) ∂base a) = ∫ ω in A, mass (state a d μ s ω) ∂base a := by
  have he := heat_set ha hd μ hs hst (BB.const 1) hA
  rw [show P (t-s) (fun _ => 1) = fun _ => 1 from funext (P_const 1 _)] at he
  simpa only [eval_one] using he

namespace Couple
variable (H : Couple a d μ ν m)
include H

lemma ordered : ∀ᵐ ω ∂base a, ∀ t, (state a d ν t ω : Measure ℝ) ≤ state a d μ t ω :=
  (Joint.regularized H.ha H.hd ν).order _ H.order

lemma nn (t) : 0 ≤ᵐ[base a] excess a d μ ν t :=
  H.ordered.mono fun _ h => sub_nonneg.mpr (mass_le (h t))

lemma int (ht : 0 ≤ t) : Integrable (excess a d μ ν t) (base a) :=
  (mass_moment H.ha H.hd μ ht).int.sub (mass_moment H.ha H.hd ν ht).int

lemma mean (ht : 0 ≤ t) : (∫ ω, excess a d μ ν t ω ∂base a) = m := by
  simp only [excess,capital]
  rw [integral_sub (mass_moment H.ha H.hd μ ht).int (mass_moment H.ha H.hd ν ht).int,
    mass_mean H.ha H.hd _ ht,mass_mean H.ha H.hd _ ht,H.init]

lemma fair (hs : 0 ≤ s) (hst : s ≤ t) (hA : MeasurableSet[flow a s] A) :
    (∫ ω in A, excess a d μ ν t ω ∂base a) = ∫ ω in A, excess a d μ ν s ω ∂base a := by
  simp only [excess,capital]
  rw [integral_sub (mass_moment H.ha H.hd μ (hs.trans hst)).int.integrableOn
    (mass_moment H.ha H.hd ν (hs.trans hst)).int.integrableOn,
    integral_sub (mass_moment H.ha H.hd μ hs).int.integrableOn
    (mass_moment H.ha H.hd ν hs).int.integrableOn,
    mass_set H.ha H.hd μ hs hst hA,mass_set H.ha H.hd ν hs hst hA]

lemma ratio_nn : ∀ᵐ ω ∂base a, 0 ≤ excess a d μ ν 1 ω / m :=
  (H.nn _).mono fun _ hw => div_nonneg hw H.pos.le

lemma prob : IsProbabilityMeasure (biased a d μ ν m) := by
  constructor
  rw [biased,shifted,bias,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((H.int zero_le_one).div_const _) H.ratio_nn,
    integral_div,H.mean zero_le_one,div_self H.pos.ne',ENNReal.ofReal_one]

lemma weight (hA : MeasurableSet A) :
    (biased a d μ ν m).real A = ∫ ω in A, excess a d μ ν 1 ω / m ∂base a := by
  rw [measureReal_def,biased,shifted,bias,withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal ((H.int zero_le_one).div_const _).integrableOn
      (ae_restrict_of_ae H.ratio_nn),ENNReal.toReal_ofReal
        (integral_nonneg_of_ae (ae_restrict_of_ae H.ratio_nn))]

lemma event (ht : t ∈ Icc (0:ℝ) 1) (hA : MeasurableSet[flow a t] A) :
    (biased a d μ ν m).real A = (∫ ω in A, excess a d μ ν t ω ∂base a)/m := by
  rw [H.weight ((flow a).le _ _ hA),integral_div,H.fair ht.1 ht.2 hA]

lemma right : ∀ᵐ ω ∂base a, IsRightContinuous (fun t => excess a d μ ν (max t 0) ω) := by
  filter_upwards [(Joint.regularized H.ha H.hd μ).cadlag,(Joint.regularized H.ha H.hd ν).cadlag]
    with ω h h'
  exact capital_right h h'

lemma backed : Backed (base a) (flow a) (biased a d μ ν m) (excess a d μ ν) m :=
  ⟨H.pos,fun _ _ => excess_meas ..,fun _ _ => H.nn _,fun _ ht => H.int ht.1,
    fun _ ht => H.mean ht.1,fun _ ht _ hA => H.event ht hA,Share.ae H.right⟩

end Couple
end StableHeat.Cut
