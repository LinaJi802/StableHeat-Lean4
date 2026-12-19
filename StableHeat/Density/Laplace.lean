import StableHeat.Heat.PointLimit
import StableHeat.SPDE.Density

/-! The pointwise Laplace formula (u:laplace). -/
noncomputable section
namespace StableHeat.SPDE
open Real Set MeasureTheory Topology Filter Heat Poisson
variable {a s L h : ℝ} {g : ℝ → ℝ} {μ : State}

lemma heatTest_shift (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L)
    (hh : 0 < h) (s y x : ℝ) :
    functionV a (fun z => L*heatTest h y z) s x = functionV a (point L h) s (x-y) := by
  simpa only [point,heatTest,neg_add_eq_sub] using (point_data hL hh).translate ha (-y) s x

lemma heatTest_prop (_hL : 0 ≤ L) (hh : 0 < h) (hs : 0 ≤ s) (x y) :
    P s (fun z => L*heatTest h y z) x = L*K (s+h) (x-y) := by
  rw [P_scale,show P s (heatTest h y) x = _ from P_K hs hh x y]

lemma heatTest_est (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L)
    (hh : 0 < h) (hs : 0 < s) (x y) :
    |functionV a (fun z => L*heatTest h y z) s x| ≤ L*(Form.Z / √s) := by
  have hd := (heatTest_data hh y).scale hL
  rw [abs_of_nonneg ((hd.sol ha s).nn x)]
  exact (hd.le ha _ _).trans ((heatTest_prop hL hh hs.le x y).le.trans
    (point_est hL hs (le_add_of_nonneg_right hh.le) (x-y)))

def diracTest (a L s y x : ℝ) := pointV a L s (x-y)
lemma dirac_data (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (hs : 0 < s) (y : ℝ) :
    Data (diracTest a L s y) := by
  simpa only [neg_add_eq_sub] using! (pointV_data ha hL hs).translation (-y)

lemma eval_dirac_limit (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (hs : 0 < s) (y : ℝ) :
    Tendsto (fun n => transform
      (functionV a (fun z => L*heatTest (mesh n) y z) s) μ) atTop
      (𝓝 (transform (diracTest a L s y) μ)) := by
  apply Real.continuous_exp.continuousAt.tendsto.comp
  apply Tendsto.neg
  apply eval_limit μ (fun n => (((heatTest_data (mesh_pos n) y).scale hL).sol ha s).meas)
    (fun n x => heatTest_est ha hL (mesh_pos n) hs x y)
  intro x
  simp only [heatTest_shift ha hL (mesh_pos _),diracTest]
  exact (kernel_limit ha hL hs (x-y)).comp mesh_limit

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω} {y : ℝ}

lemma Solution.laplace (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (hg : Data g)
    (hs : 0 ≤ s) :
    (∫ ω, transform g (X s ω) ∂P) = transform (functionV a g s) μ :=
  h.initial_laplace ha hg ⟨s,hs⟩

lemma Solution.mean (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (hg : Data g)
    (hs : 0 ≤ s) : (∫ ω, eval (X s ω) g ∂P) = eval μ (Heat.P s g) := by
  have e := h.mean_set ha hg le_rfl hs (MeasurableSet.univ : MeasurableSet[ℱ 0] univ)
  rw [setIntegral_univ,setIntegral_univ,sub_zero] at e
  have he : (fun ω => eval (X 0 ω) (Heat.P s g)) =ᵐ[P] (fun _ => eval μ (Heat.P s g)) :=
    h.initial.mono fun ω hω => congrArg (fun ν => eval ν (Heat.P s g)) hω
  exact e.trans ((integral_congr_ae he).trans (by rw [integral_const,probReal_univ,one_smul]))

lemma Solution.point_laplace (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : DensityPoint P X u s y) (hL : 0 ≤ L) :
    (∫ ω, exp (-(L*u s ω y)) ∂P) = transform (diracTest a L s y) μ := by
  let f := fun n z => L * heatTest (mesh n) y z
  have hf n : Data (f n) := (heatTest_data (mesh_pos n) y).scale hL
  have hv : Tendsto (fun n => ∫ ω, transform (f n) (X s ω) ∂P) atTop
      (𝓝 (∫ ω, exp (-(L*u s ω y)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (h.transform_integrable hd.1.le (hf n).meas (hf n).nn).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun _ => transform_bound (hf _).nn _) ?_
    filter_upwards [hd.2] with ω hω
    simp only [transform,f,eval_scale]
    exact Real.continuous_exp.continuousAt.tendsto.comp (hω.const_mul L).neg
  exact tendsto_nhds_unique (hv.congr' (.of_forall fun n => h.laplace ha (hf n) hd.1.le))
    (eval_dirac_limit ha hL hd.1 y)

end StableHeat.SPDE
