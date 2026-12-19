import checks.CutDiscount

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ}


def sourcePower (a : ℝ) (F : ℝ → ℝ → ℝ) (r x : ℝ) := (F r x)^a

lemma price_at (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (ht : t ∈ Ioc 0 T)
    (hf : BB (F t)) (hn : ∀ x, 0 ≤ F t x)
    (hv : Represents (state a d μ t ω) (density a d μ t ω)) :
    (∫ x, ∫ z, pre a d μ T F ω (t,x,z) ∂nu a) =
      velocity a d μ F (sourcePower a F) ω t - loss a d μ F ω t := by
  let ν := state a d μ t ω
  let f := F t
  let g := fun x => ψ a d (f x)
  have hg : BB g := bb_ψ ha hd hf hn
  have hh : BB (sourcePower a F t) := hf.pow (zero_lt_one.trans ha.1).le hn
  have he : eval ν (discount a d f) = eval ν (sourcePower a F t) - eval ν g :=
    integral_sub hh.integrable hg.integrable
  have hx : eval ν (fun x => g x - kill a d * f x) = eval ν g - kill a d * eval ν f :=
    (integral_sub hg.integrable (hf.scale _).integrable).trans
      (congrArg (_ - ·) (eval_scale ν _ f))
  calc
    _ = value a d μ F ω t * eval ν (fun x => g x - kill a d * f x) := by
      rw [hv.eval,pair,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [pre,reward,ite_eq_left ht,size_J (zero_lt_one.trans ha.1) hd.le,
        integral_const_mul,mark_integral ha hd (density_nn a d μ t ω x) (hn x)]
      rfl
    _ = _ := by
      rw [hx,velocity,slope,loss,he]
      dsimp only [ν,f]
      ring

/-- Absolute integrability and the price for the uncentered pre-insertion term.
Both are pathwise conclusions for almost every configuration. -/
theorem price_formula (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hf : ∀ r, BB (F r)) (hn : ∀ t x, 0 ≤ F t x)
    (hi : Integrable (Function.uncurry (pre a d μ T F)) ((base a).prod (intensity a))) :
    ∀ᵐ ω ∂base a, IntegrableOn
      (fun r => velocity a d μ F (sourcePower a F) ω r - loss a d μ F ω r) (Ioc 0 T) ∧
      price a (pre a d μ T F) ω =
      ∫ r in Ioc 0 T, velocity a d μ F (sourcePower a F) ω r - loss a d μ F ω r := by
  have hj : ∀ᵐ ω ∂base a, Integrable (pre a d μ T F ω) (intensity a) := hi.prod_right_ae
  filter_upwards [hj,Measure.ae_ae_of_ae_prod (represents ha hd μ)] with ω hω hw
  let K := fun r => velocity a d μ F (sourcePower a F) ω r - loss a d μ F ω r
  let R := pre a d μ T F ω
  change Integrable R ((volume.restrict (Ioi (0:ℝ))).prod (volume.prod (nu a))) at hω
  have he : (fun r => ∫ q, R (r,q) ∂volume.prod (nu a)) =ᵐ[volume.restrict (Ioi 0)]
      (Ioc 0 T).indicator K := by
    filter_upwards [hω.prod_right_ae,hw] with r hr he
    rw [integral_prod _ hr]
    by_cases hu : r ∈ Ioc 0 T
    · rw [indicator_of_mem hu]
      exact price_at ha hd hu (hf r) (hn r)
        ⟨(predictable _ _ _).space _ _,density_nn _ _ _ _ _,he⟩
    · simp [R,pre,reward,hu]
  have hsub : Ioc 0 T ⊆ Ioi 0 := fun _ h => h.1
  have hi' := (integrable_indicator_iff measurableSet_Ioc).mp
    (hω.integral_prod_left.congr he)
  rw [IntegrableOn,Measure.restrict_restrict_of_subset hsub] at hi'
  refine ⟨hi',?_⟩
  unfold price
  refine (integral_prod _ hω).trans ((integral_congr_ae he).trans ?_)
  rw [integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset hsub]

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.price_formula

