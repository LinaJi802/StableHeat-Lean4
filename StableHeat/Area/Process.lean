import StableHeat.Area.Lower
import StableHeat.Paper.Main

/-! The mass process of any jointly measurable solution satisfies the martingale estimate. -/
noncomputable section
namespace StableHeat.Area
open Set Real MeasureTheory Filter Topology Function SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a b s t r c d e ξ ε : ℝ} {μ : State} {A : Set Ω} {f : Ω → ℝ} {Z W : ℝ → Ω → ℝ}

open Poisson Heat
variable [IsProbabilityMeasure P] {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

def amount (X : Path Ω) (t : ℝ) (w : Ω) := mass (X t w)
def area (X : Path Ω) (w : Ω) := ∫ t in Icc (1:ℝ) 3, mass (X t w)

omit m in
lemma area_eq (X : Path Ω) (w : Ω) : area X w = total (amount X) w :=
  integral_Icc_eq_integral_Ioc

lemma area_meas (hx : Measurable (fun z : Ω × ℝ => X z.2 z.1)) : Measurable (area X) :=
  param_integral (Cut.mass_meas.comp hx)

lemma mass_budget (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ t) :
    Budget P (amount X t) (mass μ) := by
  have hc : Data (fun _ => 1) := ⟨BB.const _,fun _ => zero_le_one⟩
  have he := h.mean ha hc ht
  rw [show Heat.P t (fun _ => 1) = fun _ => 1 from funext (P_const 1 t)] at he
  refine ⟨ae_of_all _ (fun _ => mass_nn _),?_,?_⟩
  · simpa only [eval_one] using! h.eval_integrable ht hc
  · simpa only [eval_one] using! he.le

lemma fair (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hm : Measurable (fun z : Ω × ℝ => X z.2 z.1)) : Fair P ℱ (amount X) := by
  have hZ : Measurable (uncurry (amount X)) :=
    Cut.mass_meas.comp (hm.comp measurable_swap)
  refine ⟨fun t ht => Cut.mass_meas.comp (h.adapted t ht),
    fun _ ht => (mass_budget h ha ht).int,?_,?_⟩
  · have ht : ∀ᵐ t ∂time, 0 ≤ t := (ae_restrict_mem measurableSet_Ioc).mono
      fun _ h => zero_le_one.trans h.1.le
    exact (Budget.uniform hZ (fun _ => mass_nn _) (mass_nn μ)
      (ht.mono fun _ hs => mass_budget h ha hs)).int
  intro s t hs ht A hA
  have hc : Data (fun _ => 1) := ⟨BB.const _,fun _ => zero_le_one⟩
  have he := h.mean_set ha hc hs ht hA
  rw [show Heat.P (t-s) (fun _ => 1) = fun _ => 1 from funext (P_const 1 (t-s))] at he
  simpa only [eval_one,amount] using he

lemma total_sub (h : Fair P ℱ (amount X)) (k : Fair P ℱ (amount Y)) :
    total (fun t w => amount X t w - amount Y t w) =ᵐ[P] fun w => area X w - area Y w := by
  filter_upwards [h.prod.prod_left_ae,k.prod.prod_left_ae] with w hw hw'
  rw [area_eq,area_eq]
  exact integral_sub hw hw'

theorem integrated_gap (h : Fair P ℱ (amount X)) (k : Fair P ℱ (amount Y))
    (he : 0 < P.real {w | mass (X (7/4) w) ≠ mass (Y (7/4) w)}) :
    0 < P.real {w | area X w ≠ area Y w} := by
  have hh := (h.sub k).total_gap (by simpa only [amount,sub_ne_zero] using he)
  refine hh.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [total_sub h k] with w hw hn
  exact sub_ne_zero.mp (hw ▸ hn)

end StableHeat.Area

