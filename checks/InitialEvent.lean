import checks.ConditionalTwin
import Mathlib.Probability.Kernel.CondDistrib

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
variable {j : Side} {Q : Measure Record} {Z : Ω → Record}
open Side Growth
variable {A : Set Ω} {b d' L R K : ℝ}

abbrev Key := State × State × Bool

open Classical in
def key (X Y : Path Ω) (A : Set Ω) (w : Ω) : Key :=
  (X 0 w,Y 0 w,if w ∈ A then true else false)

lemma mkey (hx : Observed ℱ X) (hy : Observed ℱ Y) (hA : MeasurableSet[ℱ 0] A) :
    Measurable[ℱ 0] (key X Y A) :=
  (hx 0 le_rfl).prodMk ((hy 0 le_rfl).prodMk (Measurable.ite hA measurable_const measurable_const))

omit m in
lemma key_read (X Y : Path Ω) (A : Set Ω) :
    MeasurableSet[MeasurableSpace.comap (key X Y A) inferInstance] A := by
  refine MeasurableSpace.measurableSet_comap.mpr
    ⟨{p : Key | p.2.2 = true},measurable_snd.snd (measurableSet_singleton true),?_⟩
  ext w
  by_cases hw : w ∈ A <;> simp [key,hw]

variable [IsProbabilityMeasure P]

theorem RandomTwin.on_key (H : RandomTwin N X Y u v) (hA : MeasurableSet[ℱ 0] A) :
    ∀ᵐ w ∂P, Conditioned a (branch N X Y (key X Y A) (key X Y A w)) (X 0 w) (Y 0 w) := by
  have hb := mkey H.high.observed H.low.observed hA
  exact ae_of_ae_map (hb.mono (ℱ.le _) le_rfl).aemeasurable
    (H.split hb (x := Prod.fst) (y := fun i => i.2.1)
      measurable_fst measurable_snd.fst EventuallyEq.rfl EventuallyEq.rfl)

theorem conditional_lower {I : Type*} [mI : MeasurableSpace I] {B : Ω → I}
    {F : Record → ℝ} {G : Ω → ℝ} (hb : Measurable B)
    (hA : MeasurableSet[mI.comap B] A) (hz : Measurable Z)
    (hf : Measurable F) (hi : Integrable (F ∘ Z) P) (hg : Integrable G P)
    (he : ∀ᵐ w ∂P, w ∈ A → G w ≤ ∫ R, F R ∂condDistrib Z B P (B w)) :
    (∫ w in A, G w ∂P) ≤ ∫ w in A, F (Z w) ∂P := by
  have hh := condExp_ae_eq_integral_condDistrib hb hz.aemeasurable hf.stronglyMeasurable hi
  change _ ≤ ∫ w in A, (F ∘ Z) w ∂P
  rw [← setIntegral_condExp hb.comap_le hi hA]
  refine integral_mono_ae hg.integrableOn integrable_condExp.integrableOn ?_
  filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae hh,
    ae_restrict_mem (hb.comap_le _ hA)] with w hw hh' hw'
  exact (hw hw').trans_eq hh'.symm

end StableHeat.Restart

#print axioms StableHeat.Restart.mkey
#print axioms StableHeat.Restart.key_read
#print axioms StableHeat.Restart.RandomTwin.on_key
#print axioms StableHeat.Restart.conditional_lower

