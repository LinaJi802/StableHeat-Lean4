import checks.Contract
import checks.MarginalProof
import checks.CostDilation
import checks.MaximalClause
import checks.PropositionByCompactness
import checks.SmoothTests
import checks.CountableJumps
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

noncomputable section
namespace Manuscript.Revision
open Real MeasureTheory Set ProbabilityTheory Function Filter Topology
open scoped NNReal ENNReal ContDiff
universe u u'

/-!
# Transfer of the main theorem to the revised weak solution

Base project: LinaJi802/StableHeat-Lean4, b42cad180a310bc71ec8f039cc28fe300d1fbadd.
Place this file at the project root after running `bash verify-lean.sh`.
Run `lake env lean -DwarningAsError=true -s65536 RevisedConsistency.lean`.

The revised solution is defined here directly using Schwartz tests,
a product-a.e. left-limit density, and the initial condition. The transfer
preserves the stochastic basis and data. Regimes uses only the two sides
of the pathwise classification and the zero solution. The separate result
spectral_and_regimes also provides the spectral root and rational enclosure.

This file checks formal statements, not a parser or a transcription of every
argument in the manuscript. The comparison of the text is a separate review.
-/

section
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {X : Path Ω}

open StableHeat.Restart in
open scoped StableHeat.Restart.Space in
/-- A joint, product-a.e. statement. Reading the rational skeleton gives a
jointly measurable càdlàg version even on the exceptional paths. -/
theorem density_ae (had : Adapted 𝓕 X)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => X t w)) :
    ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))),
      X p.2.toNNReal p.1 = leftLim (fun r : ℝ => X r.toNNReal p.1) p.2 := by
  let V := recordState (fun r : ℝ => X r.toNNReal)
  have hm : Measurable V :=
    mrecordState fun r _ => (had r.toNNReal).mono (𝓕.le _) le_rfl
  let Y (w : Ω) := readState (V w)
  have hy : Measurable (fun p : Ω × ℝ => Y p.1 p.2) :=
    readState_joint.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have hl : Measurable (fun p : Ω × ℝ => leftLim (Y p.1) p.2) := by
    refine measurable_of_tendsto_metrizable' (f := fun h (p : Ω × ℝ) => Y p.1 (p.2+h))
      (𝓝[<] (0:ℝ)) (fun _ => hy.comp (measurable_fst.prodMk
        (measurable_snd.add measurable_const))) (tendsto_pi_nhds.mpr fun p => ?_)
    have ht : Tendsto (fun h : ℝ => p.2 + h) (𝓝[<] (0:ℝ)) (𝓝[<] p.2) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [id_eq,add_zero] using ((tendsto_id.mono_left
          (nhdsWithin_le_nhds (s := Iio (0:ℝ)) (a := 0))).const_add p.2)
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact add_lt_of_neg_right p.2 (show h < 0 from hh)
    exact ((readState_cadlag (V p.1)).tendsto_nhdsLT_leftLim p.2).comp ht
  have he : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))),
      Y p.1 p.2 = leftLim (Y p.1) p.2 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hy hl)).mpr
      (ae_of_all _ fun w => ae_restrict_of_ae ?_)
    exact ae_iff.mpr ((countable_jumps (readState_cadlag (V w))).measure_zero _)
  filter_upwards [he, Measure.quasiMeasurePreserving_fst.ae hc] with p hp hw
  have hv : Y p.1 = fun t : ℝ => X t.toNNReal p.1 := by
    have h := (recover (X := fun r : ℝ => X r.toNNReal) (w := p.1)
      (StableHeat.HalfLine.cadlag_iff.mp hw)).2
    have hz (t : ℝ) : (max t 0).toNNReal = t.toNNReal := Real.toNNReal_coe (r := t.toNNReal)
    simpa only [hz] using h
  rwa [hv] at hp

end

/-- Rapid decay bounds the function and its first two derivatives. -/
theorem schwartz_smooth (φ : SchwartzMap ℝ ℝ) : StableHeat.SPDE.Smooth φ := by
  let D := SchwartzMap.derivCLM ℝ ℝ
  let b := SchwartzMap.seminorm ℝ (E := ℝ) (F := ℝ) 0 0
  have bd (ψ : SchwartzMap ℝ ℝ) (x : ℝ) : |ψ x| ≤ b ψ := by
    simpa only [Real.norm_eq_abs] using ψ.norm_le_seminorm ℝ x
  have h0 : 0 ≤ b φ := (abs_nonneg _).trans (bd φ 0)
  refine ⟨φ.smooth ⊤, max (b φ) (max (b (D φ)) (b (D (D φ)))), h0.trans (le_max_left _ _), ?_⟩
  intro x
  exact ⟨(bd φ x).trans (le_max_left _ _),
    (bd (D φ) x).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (bd (D (D φ)) x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {X : Path Ω} {v : Density Ω} {a : ℝ}
  {μ : State} {N : Ω → Measure Mark}

/-- Equation (1.3). For each test individually the equality holds
outside one null set simultaneously for all nonnegative times. -/
def EquationFor (a : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (N : Ω → Measure Mark)
    (μ : State) (X : Path Ω) (v : Density Ω) (φ : ℝ → ℝ) : Prop :=
  ∃ I : ℝ≥0 → Ω → ℝ,
    (∀ t, Integral a P 𝓕 N t (fun w p => if p.1 ∈ Ioc 0 (t:ℝ) then
      φ p.2.1 * v p.1.toNNReal w p.2.1 ^ (1/a) * p.2.2 else 0) (I t)) ∧
    ∀ᵐ w ∂P, ∀ t, (∫ y, φ y ∂(X t w : Measure ℝ)) = (∫ y, φ y ∂(μ : Measure ℝ)) +
      1/2 * (∫ s in Ioc (0:ℝ) (t:ℝ), ∫ y, deriv (deriv φ) y ∂(X s.toNNReal w : Measure ℝ)) +
      I t w

/-- Definition 1.1 of the revised text. The path is extended constantly below
zero solely to express its left limit at positive real times. -/
def Weak (a : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (N : Ω → Measure Mark)
    (μ : State) (X : Path Ω) (v : Density Ω) : Prop :=
  Adapted 𝓕 X ∧ (∀ᵐ w ∂P, IsCadlag (fun t => X t w)) ∧
  (∀ᵐ w ∂P, X 0 w = μ) ∧
  (∀ t w y, 0 ≤ v t w y) ∧
  Measurable[𝓕.predictable.prod inferInstance] (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) ∧
  (∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))),
    ((leftLim (fun r : ℝ => X r.toNNReal p.1) p.2 : State) : Measure ℝ) =
      volume.withDensity fun y => ENNReal.ofReal (v p.2.toNNReal p.1 y)) ∧
  ∀ φ : SchwartzMap ℝ ℝ, EquationFor a P 𝓕 N μ X v φ

/-- The same residual gives all times. No intersection of uncountably
many probability-one events is needed. -/
theorem test_extension (hn : IsNoise a P 𝓕 N) (ha : a ∈ Ioo (1:ℝ) 2)
    (h : Solution a P 𝓕 N μ X v) (φ : SchwartzMap ℝ ℝ) : EquationFor a P 𝓕 N μ X v φ := by
  have hx := (dynamics_iff hn ha).mp h
  refine ⟨StableHeat.Statement.residual μ X φ, ?_, ?_⟩
  · intro t
    have he := Details.smooth_test hx ha (le_refl 0) t.coe_nonneg (schwartz_smooth φ)
    apply (integral_iff (bundle hn)).mpr
    apply StableHeat.HalfLine.compensated_iff.mpr
    refine (he.congr (Y := StableHeat.Statement.residual μ X φ t) ?_).prob t.coe_nonneg
    filter_upwards [initial hn ha h] with w hw
    simp only [StableHeat.Joint.output, Real.toNNReal_coe, Real.toNNReal_zero, hw]
    rfl
  · refine Filter.Eventually.of_forall fun w t => ?_
    unfold StableHeat.Statement.residual
    ring

/-- Both implications preserve the probability space, noise, filtration,
measure path, and predictable density field without modification. -/
theorem weak_iff (hn : IsNoise a P 𝓕 N) (ha : a ∈ Ioo (1:ℝ) 2) :
    Weak a P 𝓕 N μ X v ↔ Solution a P 𝓕 N μ X v := by
  constructor
  · rintro ⟨had,hc,_,hv,hp,hd,he⟩
    refine ⟨had,hc,hv,hp,?_,fun φ hφ hk => he (hk.toSchwartzMap hφ)⟩
    filter_upwards [density_ae had hc,hd] with p ht hr
    rwa [ht]
  · intro h
    have h0 := initial hn ha h
    have he := test_extension hn ha h
    obtain ⟨had,hc,hv,hp,hd,_⟩ := h
    refine ⟨had,hc,h0,hv,hp,?_,he⟩
    filter_upwards [density_ae had hc,hd] with p ht hr
    rwa [← ht]

/-- For finite nonnegative measures, positive total mass is equivalent to
the nonzero initial-state condition in part (ii). -/
theorem positive_iff (ν : State) : 0 < (∫ _ : ℝ, (1:ℝ) ∂(ν : Measure ℝ)) ↔ ν ≠ 0 := by
  rw [integral_const, smul_eq_mul, mul_one]
  constructor
  · intro hp hz
    rw [hz, FiniteMeasure.toMeasure_zero] at hp
    simp at hp
  · intro h
    have : NeZero (ν : Measure ℝ) := ⟨fun hz => h (FiniteMeasure.toMeasure_injective
      (hz.trans FiniteMeasure.toMeasure_zero.symm))⟩
    exact measureReal_univ_pos

def Pathwise (a : ℝ) (μ : State) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 m) (N : Ω → Measure Mark), IsNoise a P 𝓕 N →
    ∀ (X Y : Path Ω) (v w : Density Ω), Weak a P 𝓕 N μ X v → Weak a P 𝓕 N μ Y w →
      ∀ᵐ z ∂P, ∀ t, X t z = Y t z

def Apart (a : ℝ) (μ : State) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : Ω → Measure Mark)
    (X Y : Path Ω) (v w : Density Ω),
    IsNoise a P 𝓕 N ∧ Weak a P 𝓕 N μ X v ∧ Weak a P 𝓕 N μ Y w ∧
    0 < ∫ s in Icc (1:ℝ) 3, P.real {z | X s.toNNReal z ≠ Y s.toNNReal z}

def ZeroCase (a : ℝ) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 m) (N : Ω → Measure Mark), IsNoise a P 𝓕 N →
    Weak a P 𝓕 N 0 (fun _ _ => 0) (fun _ _ _ => 0) ∧
    ∀ (X : Path Ω) (v : Density Ω), Weak a P 𝓕 N 0 X v → ∀ᵐ z ∂P, ∀ t, X t z = 0


theorem pathwise_iff (ha : a ∈ Ioo (1:ℝ) 2) (ν : State) :
    Pathwise.{u} a ν ↔ Unique.{u} a ν := by
  constructor
  · intro h Ω m P hp F N hn X Y v w hx hy
    exact h P F N hn X Y v w ((weak_iff hn ha).mpr hx) ((weak_iff hn ha).mpr hy)
  · intro h Ω m P hp F N hn X Y v w hx hy
    exact h P F N hn X Y v w ((weak_iff hn ha).mp hx) ((weak_iff hn ha).mp hy)

theorem apart_iff (ha : a ∈ Ioo (1:ℝ) 2) (ν : State) :
    Apart a ν ↔ Separated a ν := by
  constructor
  · rintro ⟨Ω,m,P,hp,F,N,X,Y,v,w,hn,hx,hy,hs⟩
    exact ⟨Ω,m,P,hp,F,N,X,Y,v,w,hn,(weak_iff hn ha).mp hx,(weak_iff hn ha).mp hy,hs⟩
  · rintro ⟨Ω,m,P,hp,F,N,X,Y,v,w,hn,hx,hy,hs⟩
    exact ⟨Ω,m,P,hp,F,N,X,Y,v,w,hn,(weak_iff hn ha).mpr hx,(weak_iff hn ha).mpr hy,hs⟩

theorem zero_iff (ha : a ∈ Ioo (1:ℝ) 2) : ZeroCase.{u} a ↔ ZeroSolution.{u} a := by
  constructor
  · intro h Ω m P hp F N hn
    obtain ⟨hz,hu⟩ := h P F N hn
    exact ⟨(weak_iff hn ha).mp hz,fun X v hx => hu X v ((weak_iff hn ha).mpr hx)⟩
  · intro h Ω m P hp F N hn
    obtain ⟨hz,hu⟩ := h P F N hn
    exact ⟨(weak_iff hn ha).mpr hz,fun X v hx => hu X v ((weak_iff hn ha).mp hx)⟩

/-- Weak existence, also for initial data supported on a single point. -/
theorem weak_existence (ha : a ∈ Ioo (1:ℝ) 2) (ν : State) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : Ω → Measure Mark)
      (X : Path Ω) (v : Density Ω), IsNoise a P 𝓕 N ∧ Weak a P 𝓕 N ν X v := by
  obtain ⟨Ω,m,P,hp,F,N,X,v,hn,hx⟩ := existence a ha ν
  exact ⟨Ω,m,P,hp,F,N,X,v,hn,(weak_iff hn ha).mpr hx⟩

/-- The two assertions of the new Theorem 1.2 and the zero initial case.
Uniqueness here is quantified over spaces in an arbitrary universe. -/
def Regimes (c : ℝ) : Prop :=
  c ∈ Ioo (1:ℝ) 2 ∧
  (∀ a : ℝ, 1 < a → a ≤ c → ∀ ν : State, Pathwise.{u} a ν) ∧
  (∀ a : ℝ, c < a → a < 2 → ∀ ν : State, ν ≠ 0 → Apart a ν) ∧
  ∀ a ∈ Ioo (1:ℝ) 2, ZeroCase.{u} a

/-- The threshold of the two regimes must be unique even without
the spectral characterization. Use the unit point mass and the larger
of two putative thresholds. -/
theorem threshold_unique {c d : ℝ} (hc : Regimes.{0} c) (hd : Regimes.{0} d) : c = d := by
  have impossible {b e : ℝ} (hb : Regimes.{0} b) (he : Regimes.{0} e) (hlt : b < e) : False := by
    let ν : State := ⟨Measure.dirac (0:ℝ), inferInstance⟩
    have hn : ν ≠ 0 := by
      apply (positive_iff ν).mp
      change 0 < (∫ _ : ℝ, (1:ℝ) ∂Measure.dirac (0:ℝ))
      simp
    have hu : Unique.{0} e ν := (pathwise_iff.{0} he.1 ν).mp (he.2.1 e he.1.1 le_rfl ν)
    have hs := (apart_iff he.1 ν).mp (hb.2.2.1 e hlt he.1.2 ν hn)
    have hge := ((classification he.1 ν).1.mp hu).resolve_right hn
    exact not_lt.mpr hge ((classification he.1 ν).2.mp hs).1
  exact le_antisymm (le_of_not_gt (impossible hd hc)) (le_of_not_gt (impossible hc hd))

/-- The original spectral and numerical information, using the new
definition of solution for all probabilistic conclusions. -/
theorem spectral_and_regimes :
    ContinuousOn Λ (Ioo (1:ℝ) 2) ∧ StrictAntiOn Λ (Ioo (1:ℝ) 2) ∧
    ∃ c : ℝ, Regimes.{u} c ∧ Λ c = 1 ∧ (∀ a ∈ Ioo (1:ℝ) 2, Λ a = 1 → a = c) ∧
      1.91668358684080516 < c ∧ c < 1.91668358684080517 := by
  obtain ⟨hct,hst,c,hc,he,hu,hl,hr,hi,hii,hz⟩ := Manuscript.main.{u}
  refine ⟨hct,hst,c,⟨hc,?_,?_,?_⟩,he,hu,hl,hr⟩
  · intro a h₁ h₂ ν
    exact (pathwise_iff ⟨h₁,h₂.trans_lt hc.2⟩ ν).mpr (hi a h₁ h₂ ν)
  · intro a h₁ h₂ ν hn
    exact (apart_iff ⟨hc.1.trans h₁,h₂⟩ ν).mpr (hii a h₁ h₂ ν ((positive_iff ν).mpr hn))
  · intro a ha
    exact (zero_iff ha).mpr (hz a ha)

/-- Revised Theorem 1.2 with uniqueness formulated purely in terms
of the two regimes, on spaces in Type as in the separation witness. -/
theorem theorem12 : ∃! c : ℝ, Regimes.{0} c := by
  obtain ⟨_,_,c,hc,_⟩ := spectral_and_regimes.{0}
  exact ⟨c,hc,fun _ hd => threshold_unique hd hc⟩

/-- The statement after the enclosure, for every nonzero initial state. -/
theorem spectral_iff (ha : a ∈ Ioo (1:ℝ) 2) (ν : State) (hn : ν ≠ 0) :
    (Pathwise.{0} a ν ↔ 1 ≤ Λ a) ∧ (Apart a ν ↔ Λ a < 1) := by
  rw [pathwise_iff ha ν, apart_iff ha ν, (classification ha ν).1, (classification ha ν).2]
  simp [hn]

/-- Proposition 2.2 in the revised test class. -/
def ConditionalLaw : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ μ : State,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω},
    IsNoise a P 𝓕 N → Weak a P 𝓕 N μ X v →
    (∀ s t : ℝ≥0, s ≤ t → ∀ f, Datum f → ∀ V : Field,
      V 0 = f → Mild a (heatFunction f) V →
      P[(fun w => exp (-(∫ y, f y ∂(X t w : Measure ℝ)))) | 𝓕 s] =ᵐ[P]
        (fun w => exp (-(∫ y, V ((t:ℝ)-s) y ∂(X s w : Measure ℝ)))) ∧
      P[(fun w => ∫ y, f y ∂(X t w : Measure ℝ)) | 𝓕 s] =ᵐ[P]
        (fun w => ∫ y, heatFunction f ((t:ℝ)-s) y ∂(X s w : Measure ℝ))) ∧
    ∀ {Ω' : Type u'} [m' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {𝓕' : Filtration ℝ≥0 m'} {N' : Ω' → Measure Mark} {Y : Path Ω'} {v' : Density Ω'},
      IsNoise a P' 𝓕' N' → Weak a P' 𝓕' N' μ Y v' →
      Measurable (fun w t => X t w) ∧ Measurable (fun w t => Y t w) ∧
        P.map (fun w t => X t w) = P'.map (fun w t => Y t w)

theorem conditional_law : ConditionalLaw.{u,u'} := by
  intro a ha ν Ω m P hP F N X v hn hx
  obtain ⟨hfirst,hlaw⟩ := Manuscript.proposition22.{u,u'} a ha ν hn ((weak_iff hn ha).mp hx)
  refine ⟨hfirst,?_⟩
  intro Ω' m' Q hQ G M Y w hn' hy
  exact hlaw hn' ((weak_iff hn' ha).mp hy)

/-- At line 2100 the exponent in the tail integral is -a.
This is the precise multiplier in the mixed quadratic/linear cost. -/
theorem mixed_cost (ha : a ∈ Ioo (1:ℝ) 2) {x : ℝ} (hx : 0 ≤ x) :
    (∫ l, min ((x*l)^2) (x*l) ∂Replacement.levy a) =
      Replacement.c a * ((2-a)⁻¹ + (a-1)⁻¹) * x^a := by
  simpa only [Replacement.levy, Replacement.c, StableHeat.nu, StableHeat.cAlpha,
    StableHeat.Jump.cost, div_one, Details.costConstant, one_div,
    Real.one_rpow, mul_one] using Details.levy_cost_exact ha zero_lt_one hx

/-- Line 2572 has a different exact coefficient. -/
theorem distinguish_constants (ha : a ∈ Ioo (1:ℝ) 2) :
    Replacement.C a < Replacement.c a * ((2-a)⁻¹ + (a-1)⁻¹) := by
  have h₁ : 0 < a-1 := sub_pos.mpr ha.1
  have h₂ : a-1 < a := sub_lt_self _ zero_lt_one
  unfold Replacement.C
  refine mul_lt_mul_of_pos_left ?_ (StableHeat.Levy.c_pos ha)
  have hi : a⁻¹ < (a-1)⁻¹ := by
    simpa only [one_div] using one_div_lt_one_div_of_lt h₁ h₂
  linarith only [hi]

open Cutoff in
/-- Keep the original cutoff equations. The limiting path now satisfies
the revised definition, and the limit law is the same for all such solutions. -/
def Regularization : Prop :=
  (∀ T, domain T = (volume.restrict (Icc (0:ℝ) T)).prod (volume : Measure ℝ)) ∧
  ∀ a ∈ Ioo (1:ℝ) 2, ∃ B : Construction,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}, IsNoise a P 𝓕 N → ∀ μ : State,
    (∀ d > 0, Equation a d P 𝓕 N μ (B.process N μ d) (B.field N μ d) ∧
      (∀ η : State, (μ : Measure ℝ) ≤ η → ∀ᵐ w ∂P, ∀ t,
        (B.process N μ d t w : Measure ℝ) ≤ B.process N η d t w) ∧
      ∀ T, Represents P (B.field N μ d) T) ∧
    ∀ {Ω' : Type u'} [m' : MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
      {𝓖 : Filtration ℝ≥0 m'} {M : Ω' → Measure Mark} {Y : Path Ω'} {v : Density Ω'},
      IsNoise a Q 𝓖 M → Weak a Q 𝓖 M μ Y v →
      ∀ T, Represents Q v T ∧ TendstoInDistribution (Ω := fun _ : ℝ => Ω) (m := fun _ => m)
        (fun d => asL1 (B.field N μ d) T) (𝓝[>] 0) (asL1 v T) (fun _ => P) Q

theorem regularization : Regularization.{u,u'} := by
  obtain ⟨_,he,hc⟩ := proposition31_by_compactness.{u,u'}
  refine ⟨he,?_⟩
  intro a ha
  obtain ⟨B,hB⟩ := hc a ha
  refine ⟨B,?_⟩
  intro Ω m P hp F N hn ν
  obtain ⟨hb,ht⟩ := hB hn ν
  refine ⟨hb,?_⟩
  intro Ω' m' Q hQ G M Y w hn' hy
  exact ht hn' ((weak_iff hn' ha).mp hy)

end Manuscript.Revision
#print axioms Manuscript.Revision.density_ae
#print axioms Manuscript.Revision.schwartz_smooth
#print axioms Manuscript.Revision.test_extension
#print axioms Manuscript.Revision.weak_iff
#print axioms Manuscript.Revision.positive_iff
#print axioms Manuscript.Revision.pathwise_iff
#print axioms Manuscript.Revision.apart_iff
#print axioms Manuscript.Revision.zero_iff
#print axioms Manuscript.Revision.weak_existence
#print axioms Manuscript.Revision.threshold_unique
#print axioms Manuscript.Revision.spectral_and_regimes
#print axioms Manuscript.Revision.theorem12
#print axioms Manuscript.Revision.spectral_iff
#print axioms Manuscript.Revision.conditional_law
#print axioms Manuscript.Revision.mixed_cost
#print axioms Manuscript.Revision.distinguish_constants
#print axioms Manuscript.Revision.regularization
