import StableHeat.Loeb.Tracks

/-! Transfer of bounded expectations by successive bisection of the range. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {X Y : ℕ → Ω → ℝ} {x y : Sample Ω → ℝ} {C ε : ℝ}


private lemma ib {f : Ω → ℝ} (hm : Measurable f) (hb : ∀ᵐ ω ∂P, |f ω| ≤ C) :
    Integrable f P := Integrable.of_bound hm.aestronglyMeasurable C (by simpa using hb)

private lemma eb {f : Ω → ℝ} (hb : ∀ᵐ ω ∂P, |f ω| ≤ C) :
    |∫ ω, f ω ∂P| ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (f := f) (μ := P) (C := C) (by simpa using hb)

private lemma step (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω} (h : MeasurableSet A)
    (c : ℝ) : (∫ ω, A.indicator (fun _ => c) ω - c/2 ∂P) = P.real A * c - c/2 := by
  rw [integral_sub ((integrable_const c).indicator h) (integrable_const _),
    integral_indicator_const _ h,integral_const,probReal_univ,one_smul,smul_eq_mul]

private lemma bisect (k : ℕ) (h : Tracks P X x) (hm : ∀ n, Measurable (X n)) (hx : Measurable x)
    (hb : ∀ n ω, |X n ω| ≤ C) (he : 2*C*(1/2)^k < ε) :
    ∀ᶠ n in L, |(∫ ω, X n ω ∂P) - ∫ w, x w ∂law P| < ε := by
  induction k generalizing ε C X x with
  | zero =>
    simp only [pow_zero,mul_one] at he
    exact Eventually.of_forall fun n => (abs_sub _ _).trans_lt
      ((add_le_add (eb (P := P) (ae_of_all _ (hb n))) (eb (h.bounded hb))).trans_lt (by linarith))
  | succ k ih =>
    let A := fun n => {ω | 0 ≤ X n ω}
    have mA : ∀ n, MeasurableSet (A n) := fun n => measurableSet_le measurable_const (hm n)
    let Y := fun n ω => (A n).indicator (fun _ => C) ω - C/2
    let y := fun w => (ev A).indicator (fun _ => C) w - C/2
    have iY : ∀ n, Integrable (Y n) P := fun n =>
      ((integrable_const _).indicator (mA n)).sub (integrable_const _)
    have iy : Integrable y (law P) :=
      ((integrable_const _).indicator (mev mA)).sub (integrable_const _)
    have ht : Tracks P Y y := (Tracks.event_indicator P A C).sub (Tracks.const _ _)
    have hy : Tendsto (fun n => ∫ ω, Y n ω ∂P) L (𝓝 (∫ w, y w ∂law P)) := by
      simp only [Y,y,step P (mA _),step (law P) (mev mA)]
      exact ((event_real P mA).mul_const C).sub_const _
    have b : ∀ n ω, |X n ω - Y n ω| ≤ C/2 := by
      intro n ω
      have ⟨hl,hu⟩ := abs_le.mp (hb n ω)
      unfold Y
      by_cases hp : ω ∈ A n
      · rw [indicator_of_mem hp]; change 0 ≤ X n ω at hp
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      · rw [indicator_of_notMem hp]; change ¬ 0 ≤ X n ω at hp
        exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [pow_succ] at he
    obtain ⟨r,hr,hr'⟩ := exists_between (show 2*(C/2)*(1/2)^k < ε by linarith)
    have hi := ih (h.sub ht) (fun n => (hm n).sub ((measurable_const.indicator (mA n)).sub measurable_const))
      (hx.sub ((measurable_const.indicator (mev mA)).sub measurable_const)) b hr
    filter_upwards [hi,Metric.tendsto_nhds.mp hy (ε-r) (sub_pos.mpr hr')] with n hn hn'
    rw [integral_sub (ib (hm n) (ae_of_all _ (hb n))) (iY n),
      integral_sub (ib hx (h.bounded hb)) iy] at hn
    rw [Real.dist_eq] at hn'
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hn).1,(abs_lt.mp hn').1],
      by linarith [(abs_lt.mp hn).2,(abs_lt.mp hn').2]⟩

theorem Tracks.expect (h : Tracks P X x) (hm : ∀ n, Measurable (X n)) (hx : Measurable x)
    (hb : ∀ n ω, |X n ω| ≤ C) :
    Tendsto (fun n => ∫ ω, X n ω ∂P) L (𝓝 (∫ w, x w ∂law P)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
    (by norm_num)).const_mul (2*C)
  rw [mul_zero] at ht
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds he)).exists
  simpa only [Real.dist_eq] using bisect k h hm hx hb hk

end StableHeat.Loeb
