import checks.ScreenedGenerator
import checks.BellHeat


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

open Manuscript.Sobolev
variable {φ : ℝ → ℝ}


def ScreenLimit (a : ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ n : ℕ, Test (screen n * φ)) ∧
  ∀ (μ : State) (r x : ℝ),
    Tendsto (fun n => eval μ (zoom a r x (screen n * φ))) atTop (𝓝 (eval μ (zoom a r x φ))) ∧
    Tendsto (fun n => eval μ (Quadratic.transported a r x (screen n * φ))) atTop
      (𝓝 (eval μ (Quadratic.transported a r x φ)))

lemma screen_limit (hf : Smooth φ) (h : decaysTwo φ) (a : ℝ) :
    ScreenLimit a φ := by
  have ht (n) : Test (screen n * φ) :=
    ⟨(screen_test n).1.mul hf.smooth,(screen_test n).2.mul_right⟩
  refine ⟨ht,fun μ r x => ?_⟩
  have hc : Measurable (coord r x) := by unfold coord; fun_prop
  obtain ⟨B,_,hb⟩ := hf.localization
  obtain ⟨A,ha⟩ := screen_move hf h a
  constructor
  · refine SPDE.eval_limit μ (B := |r^(-p a)| * B) ?_ ?_ ?_
    · exact fun n => measurable_const.mul ((ht n).1.continuous.measurable.comp hc)
    · intro n y
      rw [zoom,abs_mul]
      exact mul_le_mul_of_nonneg_left (hb n _).1 (abs_nonneg _)
    intro y
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hf.localized (coord r x y)] with n hn
    exact congrArg (r^(-p a) * ·) hn.1.symm
  refine SPDE.eval_limit μ (B := |r^(-p a)| * A / |r|) ?_ ?_ ?_
  · exact fun n => (measurable_const.mul
      ((move_continuous (ht n).smooth a).measurable.comp hc)).div_const r
  · intro n y
    rw [Quadratic.transported,zoom,abs_div,abs_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ha n _) (abs_nonneg _))
      (abs_nonneg _)
  intro y
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [screen_same hf a (coord r x y)] with n hn
  exact congrArg (fun z => r^(-p a) * z / r) hn.symm

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.screen_limit

