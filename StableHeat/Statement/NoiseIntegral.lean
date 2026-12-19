import StableHeat.Statement.Restriction
import StableHeat.WeakLp.Power

/-! A predictable integral on [0,T] against the counting measure of
Definition 1.1. The càdlàg condition stops at T. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Filter Topology SPDE HalfLine Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a : ℝ} {N : Rain a P 𝓖} {H : SpaceDensity Ω} {T : ℝ≥0}
  {I J : ℝ≥0 → Ω → ℝ} {F : Poisson.Field Ω}

def CompensatedOn (N : Rain a P 𝓖) (F : Poisson.Field Ω) (T : ℝ≥0)
    (I : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ w ∂P, IsCadlag (fun t => I (min t T) w)) ∧
  ∀ t ≤ T, Compensated N t (segmentField F 0 t) (I t)

def noiseSup (I : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (w : Ω) :=
  sSup ((fun t => |I t w|) '' Icc 0 T)

def stoppedNoise (I : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (s : ℝ) := I (min s.toNNReal T)

omit m in
lemma noiseSup_eq (I : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    noiseSup I T = peak (stoppedNoise I T) T := by
  ext w
  unfold noiseSup peak
  congr 1
  ext b
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨s,⟨s.coe_nonneg,hs.2⟩,by simp only [stoppedNoise,Real.toNNReal_coe,min_eq_left hs.2]⟩
  · rintro ⟨s,_,rfl⟩
    exact ⟨min s.toNNReal T,⟨bot_le,min_le_right _ _⟩,rfl⟩

variable [IsProbabilityMeasure P]

theorem CompensatedOn.realTime (h : CompensatedOn N F T I) :
    IntegralOn N.extend.toNoise F T (stoppedNoise I T) := by
  refine ⟨h.1.mono fun w hw => cadlag_iff.mp hw,?_⟩
  intro s hs
  have he := Real.toNNReal_le_iff_le_coe.mpr hs.2
  have hh := compensated_iff.mp (h.2 _ he)
  rw [Real.coe_toNNReal _ hs.1] at hh
  rw [stoppedNoise,min_eq_left he]
  exact hh

lemma CompensatedOn.of_realTime {V : ℝ → Ω → ℝ}
    (h : IntegralOn N.extend.toNoise F T V) : CompensatedOn N F T (fun t => V t) := by
  refine ⟨?_,fun t ht => compensated_iff.mpr (h.fixed _ ⟨t.coe_nonneg,ht⟩)⟩
  filter_upwards [h.cadlag] with w hw
  have hu : IsCadlag (fun t : ℝ≥0 => V t w) := by
    simpa only [max_eq_left (NNReal.coe_nonneg _)] using cadlag_down hw
  exact cadlag_min hu T

theorem CompensatedOn.unique (h : CompensatedOn N F T I) (k : CompensatedOn N F T J) :
    ∀ᵐ w ∂P, ∀ t ≤ T, I t w = J t w := by
  let U := stoppedNoise I T
  let V := stoppedNoise J T
  have he (q : ℚ) : U (max q 0) =ᵐ[P] V (max q 0) :=
    (h.2 _ (min_le_right _ _)).unique (k.2 _ (min_le_right _ _))
  filter_upwards [h.realTime.cadlag,k.realTime.cadlag,ae_all_iff.mpr he] with w hi hj hw t ht
  by_contra hn
  have h₀ : U (max t 0) w - V (max t 0) w ≠ 0 := by
    simp only [U,V,stoppedNoise,max_eq_left t.coe_nonneg,Real.toNNReal_coe,min_eq_left ht]
    exact sub_ne_zero.mpr hn
  have hh : ∀ᶠ r in 𝓝[>] (t:ℝ), U (max r 0) w - V (max r 0) w ≠ 0 :=
    ((hi.isRightContinuous t).sub (hj.isRightContinuous t)).tendsto.eventually
      (eventually_ne_nhds h₀)
  obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (t:ℝ) < b from hb)
  exact hs (show (q:ℝ) ∈ Ioc (t:ℝ) b from ⟨hq,hq'.le⟩) (sub_eq_zero.mpr (hw q))

end StableHeat.Statement
