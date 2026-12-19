import StableHeat.Cloud.Formula

/-! Conditional transforms and conditional means of all deterministic
bounded tests supported on a set of finite intensity. -/
noncomputable section
namespace StableHeat.Cloud
open Set MeasureTheory ProbabilityTheory Function Filter Real Poisson
open scoped ENNReal
variable {a s t : ℝ} {f : Mark → ℝ} {A : Set (Config Mark)}

abbrev base (a : ℝ) := prob (intensity a)
abbrev mark (a : ℝ) := add (intensity a)

lemma empty {E : Type*} [MeasurableSpace E] {m : Measure E} {g : E → ℝ}
    (he : m (support g) = 0) : (∫ p, g p ∂m) = 0 :=
  integral_eq_zero_of_ae (ae_iff.mpr he)

lemma law_slab (h : Slab a s t f) (hA : MeasurableSet A)
    (ha : Fixed (intensity a) (support f) A) :
    (∫ ω in A, exp (-raw N f ω) ∂base a) =
      (base a).real A * exp (∫ x, exp (-f x)-1 ∂intensity a) := by
  let B := support f
  let g := fun x => exp (-f x)
  let Y := fun ω => ENNReal.ofReal (exp (-raw N f ω))
  have hB : MeasurableSet B := h.meas (measurableSet_singleton _).compl
  have hf := h.finite
  have hj : Measurable (raw N f) := mraw h.meas
  have hm : Measurable g := h.meas.neg.exp
  have hy : Measurable Y := hj.neg.exp.ennreal_ofReal
  have hi : IntegrableOn g B (intensity a) := by
    obtain ⟨C,hC⟩ := h.size
    exact IntegrableOn.of_bound hf hm.aestronglyMeasurable (exp C)
      (ae_of_all _ fun x => by
        rw [norm_eq_abs,abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr ((neg_le_abs _).trans (hC x)))
  have hg : ∀ᵐ ω ∂base a, ∀ x ∈ B,
      Y (mark a ω x) = ENNReal.ofReal (g x)*Y ω := by
    filter_upwards [(raw_int (intensity a) h.meas h.integrable).1] with ω hw
    intro x hx
    rw [show Y (mark a ω x) = ENNReal.ofReal (exp (-(∫ p, f p ∂N (add (intensity a) ω x)))) by rfl,
      add_N,integral_add_measure hw (integrable_dirac (by finiteness)),integral_dirac,neg_add,exp_add,
      ENNReal.ofReal_mul (exp_pos _).le,mul_comm]
    rfl
  have he := on_event (intensity a) hB hf hA ha hy hm.ennreal_ofReal
    (show 0 ≤ ∫ x in B, g x ∂intensity a from integral_nonneg fun _ => (exp_pos _).le)
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)).symm hg (by
      intro ω hz
      simp only [Y,raw,empty (g := f) hz,neg_zero,exp_zero,ENNReal.ofReal_one])
  have hc : IntegrableOn (fun _ => (1:ℝ)) B (intensity a) :=
    integrableOn_const hf.ne
  have hu : (∫ x, exp (-f x)-1 ∂intensity a) = (∫ x in B, g x ∂intensity a)-(intensity a).real B := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) (by
      intro x hx; simp [show f x = 0 from notMem_support.mp hx]),
      integral_sub hi hc,setIntegral_const,smul_eq_mul,mul_one]
  rw [hu,integral_eq_lintegral_of_nonneg_ae (f := fun ω => exp (-raw N f ω)) (ae_of_all _ fun _ => (exp_pos _).le)
    hj.neg.exp.aestronglyMeasurable]
  exact (congrArg ENNReal.toReal he).trans (by
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le]; rfl)

lemma mean_slab (h : Slab a s t f) (hA : MeasurableSet A)
    (ha : Fixed (intensity a) (support f) A) :
    (∫ ω in A, raw N f ω ∂base a) = (base a).real A * ∫ x, f x ∂intensity a := by
  let H := A.indicator (fun _ => (1:ℝ))
  let F := fun (ω : Config Mark) x => H ω * f x
  have hH : Measurable H := measurable_const.indicator hA
  have hm : Measurable (uncurry F) := (hH.comp measurable_fst).mul (h.meas.comp measurable_snd)
  have hi : Integrable (uncurry F) ((base a).prod (intensity a)) :=
    ((integrable_const (μ := base a) (1:ℝ)).indicator hA).mul_prod h.integrable
  have he : (fun p : Config Mark × Mark => F (mark a p.1 p.2) p.2) =ᵐ[(base a).prod (intensity a)]
      uncurry F := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with p hp
    by_cases hx : f p.2 = 0
    · simp [uncurry,F,hx]
    change H (add (intensity a) p.1 p.2)*f p.2 = H p.1*f p.2
    by_cases hw : p.1 ∈ A
    · simp only [H,indicator_of_mem ((hp p.2 hx).mpr hw),indicator_of_mem hw]
    · simp only [H,indicator_of_notMem (mt (hp p.2 hx).mp hw),indicator_of_notMem hw]
  have hu := (integral_transfer (intensity a) hm (hi.congr he.symm)).2.2
  refine Eq.trans ?_ (hu.trans ((integral_congr_ae he).trans ?_))
  · rw [← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards with ω
    by_cases hw : ω ∈ A <;> simp [F,H,raw,hw]
  · rw [integral_prod _ hi]
    simp only [uncurry,F,integral_const_mul,integral_mul_const,H]
    rw [integral_indicator hA,setIntegral_const,smul_eq_mul,mul_one]

end StableHeat.Cloud
