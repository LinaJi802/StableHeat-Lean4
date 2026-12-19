import StableHeat.Regular.Mean
import StableHeat.Approx.Bound

/-! The finite activity equation uses the same closed compensated integral as the equation without cutoff. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ} {b r w z y : ℝ} {X Y : ℝ → State}

open Poisson
lemma reward_known (a d μ s t) (hm : Measurable (Function.uncurry F)) :
    Known (flow a) (reward a d μ s t F) := by
  let _ := predict (flow a)
  have hp := predict_mark (flow a)
  have h : Measurable (fun q : World × Mark => bill a d μ q.1 q.2) := by
    have hu : Measurable (fun q : World × Mark => history q.2.1 q.1) :=
      (history_pred a).comp (predict_time (flow a))
    have hv := mbill a d μ hu hp
    simp only [bill,pay,history_limit] at hv
    exact hv
  exact Measurable.ite (hp.fst measurableSet_Ioc)
    (h.ennreal_toReal.mul (hm.comp (hp.fst.prodMk hp.snd.fst))) measurable_const

lemma reward_time (a d μ s t F ω) (p : Mark) (hp : p.1 ∉ Ioc s t) :
    reward a d μ s t F ω p = 0 := ite_eq_right hp

lemma size_J (ha : 0 < a) (hd : 0 ≤ d) (μ ω) (p : Mark) :
    size a d μ ω p = J a d (density a d μ p.1 ω p.2.1) p.2.2 := by
  rcases lt_or_ge 0 p.2.2 with hp|hp
  · exact size_eq ha hd μ ω p hp
  have hu := mul_nonpos_of_nonneg_of_nonpos
    (SPDE.Dynkin.root_nonneg a (density_nn a d μ p.1 ω p.2.1)) hp
  simp [size,bill,pay,jump,ENNReal.ofReal_of_nonpos hp,J,
    max_eq_right (sub_nonpos.mpr (hu.trans hd))]

def cutfield (a d : ℝ) (u : Density World) (f : ℝ → ℝ) (s t : ℝ) (ω : World) (p : Mark) :=
  if p.1 ∈ Ioc s t then f p.2.1 * J a d (u p.1 ω p.2.1) p.2.2 else 0

lemma cutfield_eq (ha : 0 < a) (hd : 0 ≤ d) (μ f s t) :
    cutfield a d (density a d μ) f s t = reward a d μ s t (fun _ => f) := by
  ext ω p; simp [cutfield,reward,size_J ha hd,mul_comm]

theorem stochastic_equation (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : Smooth f) :
    Poisson.IsIntegral (noise a) (∀ x, 0 ≤ f x) s t
      (cutfield a d (density a d μ) f s t ∘ project a)
      ((fun ω => eval (state a d μ t ω) f - eval (state a d μ s ω) f -
        drift (state a d μ) f ω s t) ∘ project a) := by
  obtain ⟨B,hB⟩ := hf.bb.bound
  rw [cutfield_eq (zero_lt_one.trans ha.1) hd.le]
  have hm : Measurable (Function.uncurry fun _ : ℝ => f) := hf.bb.meas.comp measurable_snd
  have hi := reward_aware ha hd μ hs hst hm (fun _ => hB)
  have hp (h : ∀ x, 0 ≤ f x) (ω p) : 0 ≤ reward a d μ s t (fun _ => f) ω p := by
    unfold reward; split
    · exact mul_nonneg (size_nn _ _ _ _ _) (h _)
    · exact le_rfl
  obtain ⟨q⟩ := hi.stochastic (reward_known a d μ s t hm) hs hst (reward_time _ _ _ _ _ _) hp
  have he := (preserve a).quasiMeasurePreserving.ae (weak ha hd μ hs hst hf)
  refine ⟨⟨_,_,_,q.simple,q.fieldLimit,q.fieldDom,?_,q.dom⟩⟩
  filter_upwards [he,q.limit] with ω hw hq
  dsimp only [Function.comp_apply] at hq ⊢
  rwa [hw]

end StableHeat.Cut
