import checks.SpatialDrift

/-! The bracket of the log-gap integral on the full product of Lebesgue
space and the stable mark space. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def major (a D : ℝ) (V f g : ℝ → ℝ) (y : ℝ) :=
  2*(star a D V f g y * logConstant a + a*(a-1)*(g y * source a V y) +
    4*psi a D V f g y)

lemma major_int (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) :
    Integrable (major a D V f g) ∧
    (∫ y, major a D V f g y) = 2*((∫ y, star a D V f g y)*logConstant a +
      a*(a-1)*pair g (source a V) + 4*(∫ y, psi a D V f g y)) := by
  have hi := (star_int S ha hv hD).mul_const (logConstant a)
  have hj := (S.low.integral (power_data hv (zero_le_one.trans ha.1.le)).toBB).const_mul (a*(a-1))
  have hk := (psi_int S ha hv D).const_mul 4
  refine ⟨((hi.add hj).add hk).const_mul _,?_⟩
  have hl : Integrable (fun y => star a D V f g y * logConstant a +
      a*(a-1)*(g y * source a V y)) := hi.add hj
  unfold major
  rw [integral_const_mul,integral_add hl hk,integral_add hi hj,
    integral_mul_const,integral_const_mul,integral_const_mul,pair]

lemma bracket_ae (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (8/9:ℝ) 1)
    (hv : Data V) (hD : 0 < D) :
    ∀ᵐ y ∂volume, bySite a V f g (bracket b D) y ∈ Icc 0 (major a D V f g y) := by
  filter_upwards [S.order] with y hy
  have he := (local_bracket ha hb hD (bg_nn S hv a y) (dx_nn S ha hv hy)).2
  rw [bg_power S ha hv] at he
  simp only [bySite,field]
  refine ⟨he.1,he.2.trans ?_⟩
  have hm : a*(bg a V g y)^(a-1)*(dx a V f g y / D) ≤ psi a D V f g y :=
    mixed ha.1 (S.low.nn y) hy (hv.nn y) hD
  rw [major,star]
  linarith only [hm]

lemma bracket_regular (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (8/9:ℝ) 1)
    (hv : Data V) (hD : 0 < D) :
    regular a V f g (bracket b D) := by
  refine of_bound (mark_field S hv a ?_) (major_int S ha hv hD).1 ?_
  · unfold bracket tilt jump boost; fun_prop
  filter_upwards [S.order,bracket_ae S ha hb hv hD] with y hy he
  have hn := bg_nn S hv a y
  have hp := dx_nn S ha hv hy
  refine ⟨?_,?_,he.2⟩
  · simp only [field]; exact (local_bracket ha hb hD hn hp).1
  exact (Levy.ae_pos a).mono fun _ hz => (bracket_point hb hD hn hp hz.le).1

lemma bracket_full (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (8/9:ℝ) 1)
    (hr : 0 < r) (hD : 0 < D) (x) :
    let V := infiniteTest a r x
    full a r V f g (bracket b D) ≤ 2*(Istar a D r V f g * logConstant a +
      a*(a-1)*U a r V g + 4*PiD D V f g (potential a r x)) := by
  have hv := infinite_data ha hr x
  have hi := bracket_regular S ha hb hv hD
  obtain ⟨hj,he⟩ := major_int S ha hv hD
  have ht := integral_mono_ae hi.sites hj ((bracket_ae S ha hb hv hD).mono fun _ h => h.2)
  rw [he] at ht
  dsimp only
  rw [hi.eq,Istar,U,← pi_eq ha hr]
  refine (mul_le_mul_of_nonneg_left ht hr.le).trans_eq ?_
  ring

lemma logConstant_nn (a) : 0 ≤ logConstant a :=
  integral_nonneg_of_ae ((Levy.ae_pos a).mono fun _ hz => logSquare_nn hz.le)

def bracketConstant (a : ℝ) := 2*((comparison a+1)*logConstant a + a*(a-1) + 4)*(p a+1)

theorem bracket_estimate (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (8/9:ℝ) 1)
    (hr : 0 < r) (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) (hu : D ≤ 1) :
    let V := infiniteTest a r x
    regular a V f g (bracket b D) ∧
    full a r V f g (bracket b D) ≤ bracketConstant a * (U a r V g + J a D r V f g + 1) := by
  have hv := infinite_data ha hr x
  have hi := bracket_regular S ha hb hv hD
  have ht := bracket_full S ha hb hr hD x
  let V := infiniteTest a r x
  let A := Istar a D r V f g
  let B := PiD D V f g (potential a r x)
  let C := J a D r V f g
  let Z := U a r V g
  have hb' : 0 ≤ B ∧ B ≤ p a := pi_bound S ha hr he hD
  have hc : 0 ≤ C := J_nn S ha hv hD hr.le
  have hz : 0 ≤ Z := mul_nonneg hr.le
    (S.low.pair_nn (power_data hv (zero_le_one.trans ha.1.le)).nn)
  have hp := hb'.1.trans hb'.2
  have hf := pos ha
  have hl := logConstant_nn a
  have h₁ : C+B ≤ (p a+1)*(Z+C+1) := by
    nlinarith only [hb'.2,hz,mul_nonneg hp (add_nonneg hz hc)]
  have h₂ : Z ≤ (p a+1)*(Z+C+1) := by
    nlinarith only [hc,mul_nonneg hp (by positivity : 0 ≤ Z+C+1)]
  have h₃ : B ≤ (p a+1)*(Z+C+1) := (le_add_of_nonneg_left hc).trans h₁
  have h₄ : A ≤ (comparison a+1)*(C+B) := (gcost S ha hr he hD).2.2.2.2 hu
  have h₅ := mul_le_mul_of_nonneg_right
    (h₄.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))) hl
  have h₆ := mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (zero_le_one.trans ha.1.le) (sub_nonneg.mpr ha.1.le))
  refine ⟨hi,ht.trans ?_⟩
  change 2*(A*logConstant a+a*(a-1)*Z+4*B) ≤ bracketConstant a*(Z+C+1)
  unfold bracketConstant
  linarith only [h₅,h₆,h₃]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.bracket_estimate

