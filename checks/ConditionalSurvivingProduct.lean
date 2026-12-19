import checks.PairSurvival

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Manuscript.Details (inf_lower inf_strict)
open ProbabilityTheory
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

lemma pair_initial (a d u v f g L w) :
    pairProduct a d u v f g L 0 w = localTest f u * localTest g v := by
  have he : ↑(0:ℝ) ≤ pairExit a d u v f g w := alarm_nn .. 
  rw [pairProduct,held,halt_of_le he,fullValue,reduction,mul_zero,neg_zero,exp_zero,one_mul]
  change localTest f (evolve a d u 0 w) * localTest g (evolve a d v 0 w) = _
  rw [evolve_zero,evolve_zero]

lemma condition_at_zero (hm : Supermartingale (fun r : ℝ≥0 => D r)
    (HalfLine.shorten (flow a)) (base a)) (ht : 0 ≤ t) :
    (base a)[D t | flow a 0] ≤ᵐ[base a] D 0 := by
  have he := hm.condExp_ae_le (show (0:ℝ≥0) ≤ ⟨t,ht⟩ from ht)
  exact he

theorem conditional_product (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hf : Mask f L) (hg : Mask g L)
    (h : ∀ y, f y*g y = 0) (ht : 0 ≤ t) :
    ∀ᵐ w ∂base a, (base a)[survivalValue a d u v f g t | flow a 0] w ≤
      exp (4*L*t) * (net u * net v) := by
  have hm := (pair_supermartingale ha hd hu hv hf hg h).1
  have hh := condition_at_zero (D := pairProduct a d u v f g L) hm ht
  have hc := condExp_mono (m := flow a 0) (surviving_product ha hd hu hv hf hg h ht).int
    ((pair_budget ha hd hu hv hf hg h ht).int.const_mul (exp (4*L*t)))
    (survival_le ha hd hu hv hf hg h ht)
  filter_upwards [hc,hh,condExp_smul (μ := base a) (exp (4*L*t))
    (pairProduct a d u v f g L t) (flow a 0)] with w hw h₁ h₂
  refine hw.trans (h₂.trans_le ?_)
  rw [Pi.smul_apply,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [pair_initial] at h₁
  exact h₁.trans (mul_le_mul (hf.mass hu).2 (hg.mass hv).2 (hg.mass hv).1 hu.nn)

lemma close_means_apart (hr : grid i ≤ Selection.distance s (y-x))
    (hs : 0 ≤ s) (ht : s < H.pause i) : grid i ≤ |x-y| := by
  rw [Selection.distance,abs_of_nonneg hs,le_max_iff,abs_sub_comm y x] at hr
  exact hr.resolve_left (not_le.mpr ((Real.sqrt_lt hs (grid_pos i).le).mpr
    (ht.trans_le (H.pause_small i))))

lemma product_rate (H : Target) (i : ℕ) :
    exp (4*(H.C/(grid i)^2)*H.pause i) ≤ exp 1 := by
  apply exp_le_exp.mpr
  unfold Target.pause
  linarith only [H.time.short (Mix.grid_mem i)]

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.pair_initial
#print axioms StableHeat.Cut.Concentration.conditional_product
#print axioms StableHeat.Cut.Concentration.close_means_apart
#print axioms StableHeat.Cut.Concentration.product_rate

