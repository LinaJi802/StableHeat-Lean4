import checks.LocalPowers

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Upper bounds for the log-gap drift and nonnegativity of its
quadratic variation rate. The signed drift has to be combined
before integration at the origin of the Lévy measure. -/

lemma residual_upper (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (hD : 0 < D)
    (hb : b ∈ Icc (8/9:ℝ) 1) (hv : Data V) :
    full a r V f g (remainder b D) ≤ Istar a D r V f g * logConstant a := by
  have hi := remainder_regular S ha hb hv hD
  have h := integral_mono_ae hi.sites ((star_int S ha hv hD).mul_const (logConstant a))
    ((remainder_ae S ha hb hv hD).mono fun _ he => he.2)
  rw [hi.eq,Istar,mul_assoc,← integral_mul_const]
  exact mul_le_mul_of_nonneg_left h hr.le

lemma local_gap (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (hp : p a < 10/9)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) :
    let V := infiniteTest a r x
    (rates a D r x f g).gap ≤ U a r V g + Istar a D r V f g * logConstant a ∧
    0 ≤ (rates a D r x f g).gapVar := by
  have hb : (8/9:ℝ) ∈ Icc (8/9:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  have hv := infinite_data ha hr x
  have h₁ := glog S ha hp hb hr he hD
  have h₂ := (cross_full S ha hr he hD).1
  have hn : 0 ≤ U a r (infiniteTest a r x) g := mul_nonneg hr.le
    (S.low.pair_nn (power_data hv (zero_le_one.trans ha.1.le)).nn)
  constructor
  · dsimp only [rates]
    rw [h₁.2.1]
    exact add_le_add ((sub_le_self _ (mul_nonneg (by norm_num) h₂)).trans
      (div_le_self hn (one_lt_p ha).le)) (residual_upper S ha hr hD hb hv)
  dsimp only [rates]
  rw [(bracket_regular S ha hb hv hD).eq]
  exact mul_nonneg hr.le (integral_nonneg_of_ae
    ((bracket_ae S ha hb hv hD).mono fun _ h => h.1))

def localCap (a h M : ℝ) :=
  2*(M*poleCap a h^a) + 16*(2*(M*(poleCap a h^a*M^a)))

variable {M : ℝ}

lemma forces_bounded (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (hD : 0 < D) (hm : max (SPDE.total f) D⁻¹ ≤ M)
    (hh : 0 < h) (ht : r ∈ Icc h 2) (x) :
    (rates a D r x f g).cost ≤ localCap a h M ∧
    Istar a D r (infiniteTest a r x) f g ≤ localCap a h M := by
  have hv := infinite_data ha hr x
  have hb := pole_cap ha hh ht.1 x
  have h₁ := local_star S ha hr hD hm ht.2 hv hb
  have h₂ := local_U S ha hr ((le_max_left _ _).trans hm) ht.2 hv hb
  have h₃ := forward_cost S ha hv hD hr.le
  have h₄ := (charge_budget S ha hr hD x).pos
  have h₅ : 0 ≤ U a r (infiniteTest a r x) g := mul_nonneg hr.le
    (S.low.pair_nn (power_data hv (zero_le_one.trans ha.1.le)).nn)
  dsimp only [rates,localCap]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.residual_upper
#print axioms StableHeat.Growth.Sampling.local_gap
#print axioms StableHeat.Growth.Sampling.forces_bounded

