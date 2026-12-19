import StableHeat.Tight.Estimate

/-! A one-sided exponential estimate without any second moments. It yields uniform integrability of the total mass as the cutoff vanishes. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

open Jump Poisson
variable {h ε C : ℝ} {F : ℝ → ℝ → ℝ}

lemma exponential_bound {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {F : Poisson.Field Ω} {X : Ω → ℝ}
    (h : Poisson.IsIntegral N True s t F X) :
    Budget P (fun ω => exp (-X ω - Poisson.action (intensity a) (F ω))) 1 := by
  obtain ⟨q⟩ := h
  have hu (n) := (q.simple n).exponential trivial
  have he := fatou_bound (Y := fun n => Elementary.density (q.Y n) (q.V n))
    (P := P) (X := fun ω => exp (-X ω - Poisson.action (intensity a) (F ω)))
    (fun n => (hu n).integrable) (fun _ => ae_of_all _ fun _ => (exp_pos _).le)
    ((q.limit.and q.cost_limit).mono fun _ he => (he.1.neg.sub he.2).rexp)
    (fun n => (hu n).integral.le)
  exact ⟨ae_of_all _ fun _ => (exp_pos _).le,he.1,he.2⟩

lemma exp_aware {F : Poisson.Field World} (h : Aware a F) (hk : Known (flow a) F)
    (hs : 0 ≤ s) (hst : s ≤ t) (hu : ∀ ω p, p.1 ∉ Ioc s t → F ω p = 0)
    (hn : ∀ ω p, 0 ≤ F ω p) :
    Budget (base a) (fun ω => exp (-centered a F ω - Poisson.action (intensity a) (F ω))) 1 := by
  have he := exponential_bound (h.stochastic hk hs hst hu (b := True) (fun _ => hn))
  have hm : Measurable fun ω => Poisson.action (intensity a) (F ω) :=
    (toll_cont.measurable.comp h.meas).stronglyMeasurable.integral_prod_right'.measurable
  have hp : Measurable fun ω => exp (-centered a F ω - Poisson.action (intensity a) (F ω)) :=
    (h.centered_meas.neg.sub hm).exp
  exact Budget.of_cap hp (ae_of_all _ fun _ => (exp_pos _).le) zero_le_one
    (((preserve a).lintegral_comp hp.ennreal_ofReal).symm.trans_le he.cap)

lemma exp_ineq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    exp (-u) ≤ exp (-u-v) + v := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-v)) (exp_pos (-u)).le
  have hf := mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr hu)) hv
  rw [sub_eq_add_neg,exp_add]
  nlinarith only [he,hf]

lemma exp_control {q u A : World → ℝ} (hm : Measurable u)
    (hu : ∀ ω, 0 ≤ u ω) (hi : Integrable u (base a)) (hmean : ∫ ω, u ω ∂base a = C)
    (he : Budget (base a) q 1)
    (hv : Budget (base a) A h)
    (hc : ∀ᵐ ω ∂base a, exp (-u ω - A ω) = exp (-C) * q ω) :
    Budget (base a) (fun ω => κ (u ω)) (κ C + h) := by
  have hb := (he.scale (exp_pos (-C)).le).add hv
  have hp : Budget (base a) (fun ω => exp (-u ω)) (exp (-C)*1+h) := by
    refine hb.mono hm.neg.exp (ae_of_all _ fun _ => (exp_pos _).le) ?_
    filter_upwards [hv.nn,hc] with ω hw hs
    exact (exp_ineq (hu _) hw).trans_eq (congrArg (· + A ω) hs)
  have hj : Integrable (fun ω => exp (-u ω) - 1) (base a) := hp.int.sub (integrable_const (1:ℝ))
  refine ⟨ae_of_all _ (fun _ => κ_nn _),hj.add hi,?_⟩
  unfold κ
  rw [integral_add hj hi,integral_sub hp.int (integrable_const _),hmean,integral_const,
    probReal_univ,one_smul]
  linarith [hp.le]

end StableHeat.Cut
