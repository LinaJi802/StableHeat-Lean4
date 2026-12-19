import StableHeat.Regular.Equation
import StableHeat.Picard.Order

/-! First moment in the original filtration. In particular the total mass is a true martingale. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

lemma initial (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) :
    ∀ᵐ ω ∂base a, state a d μ 0 ω = μ :=
  (good ha hd μ).mono fun _ h => h.initial (zero_lt_one.trans ha.1) hd.le

lemma eval_int (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (ht : 0 ≤ t) (hf : BB f) :
    Integrable (fun ω => eval (state a d μ t ω) f) (base a) := by
  refine ((increment_int ha hd μ le_rfl ht hf).add (integrable_const
    (eval μ (P t f)))).congr ?_
  filter_upwards [initial ha hd μ] with ω hw
  simp only [Pi.add_apply,increment,hw,sub_zero,sub_add_cancel]

theorem heat_set (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : BB f) {A : Set World} (hA : MeasurableSet[flow a s] A) :
    (∫ ω in A, eval (state a d μ t ω) f ∂base a) =
      ∫ ω in A, eval (state a d μ s ω) (P (t-s) f) ∂base a := by
  have he := martingale ha hd μ hs hst hf hA
  unfold increment at he
  rw [integral_sub (eval_int ha hd μ (hs.trans hst) hf).integrableOn
    (eval_int ha hd μ hs (hf.propagate _)).integrableOn] at he
  exact sub_eq_zero.mp he

theorem heat_mean (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (ht : 0 ≤ t) (hf : BB f) :
    (∫ ω, eval (state a d μ t ω) f ∂base a) = eval μ (P t f) := by
  have he := heat_set ha hd μ le_rfl ht hf MeasurableSet.univ
  rw [Measure.restrict_univ,sub_zero] at he
  exact he.trans ((integral_congr_ae ((initial ha hd μ).mono fun _ h =>
    congrArg (fun X => eval X (P t f)) h)).trans (by simp))

lemma mass_moment (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 ≤ t) :
    Budget (base a) (fun ω => mass (state a d μ t ω)) (mass μ) := by
  have hi := eval_int ha hd μ ht (BB.const 1)
  have he := heat_mean ha hd μ ht (BB.const 1)
  simp only [eval_one] at hi
  rw [show P t (fun _ => 1) = fun _ => 1 from funext (P_const 1 t),eval_one] at he
  simp only [eval_one] at he
  exact ⟨ae_of_all _ fun _ => mass_nn _,hi,he.le⟩

lemma mdens_budget (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 < t) :
    Budget ((base a).prod volume) (fun q => density a d μ t q.1 q.2) (mass μ) := by
  refine Budget.prod (mdensity a d μ measurable_const measurable_fst measurable_snd)
    (ae_of_all _ fun _ => density_nn _ _ _ _ _ _) (mass_moment ha hd μ ht.le) ?_
  filter_upwards [represents_at ha hd μ ht] with ω hw
  have h : Represents (state a d μ t ω) (density a d μ t ω) :=
    ⟨(predictable _ _ _).space _ _,density_nn _ _ _ _ _,hw⟩
  refine ⟨ae_of_all _ h.nn,h.slice.int,?_⟩
  simpa [pair] using (h.eval (fun _ => 1)).symm.le

end StableHeat.Cut
