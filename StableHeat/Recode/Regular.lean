import StableHeat.Recode.Parameters
import StableHeat.Recode.Integral
import StableHeat.Counting.Main
import StableHeat.Existence

/-! The regularized weak solution built on the prescribed filtered probability space. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}
open Cloud (World base flow noise bins mbins)
variable [IsProbabilityMeasure P]

open SPDE Joint
variable {μ ν : State} {d : ℝ} {X : Path Ω} {u : Density Ω} {R : Rain a P ℱ}

def cutInput (a d : ℝ) (u : Density Ω) (f : ℝ → ℝ) (s t : ℝ) (w : Ω) (p : Mark) :=
  if p.1 ∈ Ioc s t then f p.2.1 * Cut.J a d (u p.1 w p.2.1) p.2.2 else 0

structure CutSolution (R : Rain a P ℱ) (d : ℝ) (μ : State) (X : Path Ω) (u : Density Ω) : Prop
    extends Paper.Process P ℱ μ X u where
  finite : ∀ T, ∀ᵐ w ∂P, Integrable (panel u w) (strip T)
  equation : ∀ s ≥ 0, ∀ t ≥ s, ∀ f, Smooth f →
    IsIntegral R.toNoise (∀ x, 0 ≤ f x) s t (cutInput a d u f s t) (output X f s t)

namespace Rain
variable (R)

def path (d : ℝ) (μ : State) (t : ℝ) (w : Ω) := buildState a d μ (R.N w) t

def field (d : ℝ) (μ : State) (t : ℝ) (w : Ω) := buildDensity a d μ (R.N w) t

lemma field_pred (d μ) : Predictable ℱ (R.field d μ) :=
  predictable_pull (j := R.config) (u := Cut.density a d μ) R.config_adapted (Cut.predictable a d μ)

theorem regular (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) :
    CutSolution R d μ (R.path d μ) (R.field d μ) := by
  have h := regularized ha hd μ
  have hh := R.config_law.quasiMeasurePreserving
  exact ⟨⟨fun t _ => (h.adapted t).comp (R.config_adapted t),hh.ae h.cadlag,hh.ae h.initial,
      fun t w x => Cut.density_nn _ _ _ _ _ _,R.field_pred d μ,
      (R.config_law.prod (MeasurePreserving.id (volume.restrict (Ioi (0:ℝ))))).quasiMeasurePreserving.ae
        h.represents⟩,fun T => hh.ae (h.finite T),fun s hs t ht f hf =>
    integral_pull R.sample_law R.sample_adapted R.same (h.equation s hs t ht f hf)⟩

theorem order (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (h : (μ : Measure ℝ) ≤ ν) :
    ∀ᵐ w ∂P, ∀ t, (R.path d μ t w : Measure ℝ) ≤ R.path d ν t w :=
  R.config_law.quasiMeasurePreserving.ae ((regularized ha hd μ).order ν h)

end Rain

omit [IsProbabilityMeasure P] in
lemma mcutInput (a d s t) (hu : Predictable ℱ u) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (uncurry (cutInput a d u g s t)) := by
  have hm : Measurable fun p : Ω × Mark => u p.2.1 p.1 p.2.2.1 :=
    hu.meas.comp ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd.fst)
  unfold uncurry cutInput Cut.J SPDE.Dynkin.root
  exact Measurable.ite (measurable_snd.fst measurableSet_Ioc) ((hg.comp measurable_snd.snd.fst).mul
    ((((hm.pow measurable_const).mul measurable_snd.snd.snd).sub measurable_const).max
      measurable_const)) measurable_const

theorem CutSolution.weak (h : CutSolution R d μ X u) {g : ℝ → ℝ} (hg : Test g) :
    ∃ I : ℝ → Ω → ℝ, (∀ᵐ w ∂P, IsCadlag (fun t => I (max t 0) w)) ∧
    (∀ t ≥ 0, ProbIntegral R.toNoise 0 t (cutInput a d u g 0 t) (I t)) ∧
    ∀ᵐ w ∂P, ∀ t ≥ 0, eval (X t w) g = eval μ g +
      (1/2:ℝ) * (∫ r in Ioc (0:ℝ) t, eval (X r w) (deriv (deriv g))) + I t w := by
  refine ⟨fun t => output X g 0 t,h.cadlag.mono fun _ hw => Paper.output_cadlag hw hg,
    fun t ht => ((h.equation 0 le_rfl t ht g hg.smooth).localIntegral
      (mcutInput _ _ _ _ h.predictable hg.meas)).prob ht,?_⟩
  filter_upwards [h.initial] with w hw
  intro t _
  unfold output drift lap
  rw [hw]
  ring

end StableHeat.Counting

