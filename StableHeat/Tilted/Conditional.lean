import StableHeat.Tilted.Moment

/-! A uniform bound on the conditional change under the mass bias. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}

namespace Share
variable (q₀ : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
include q₀


lemma drift (hs : 0 ≤ s) (hle : s ≤ t) (ht : t ≤ 1)
    (hA : MeasurableSet[ℱ s] A) (hf : Data f) (hc : Continuous f) (hb : ∀ y, f y ≤ C) :
    |(∫ ω in A, observe (Y t ω) f ∂Q₀) -
      ∫ ω in A, observe (Y s ω) (Heat.P (t-s) f) ∂Q₀| ≤ 2*(t-s)*C^(a-1)*(Q₀).real A := by
  let _ := q₀.prob
  have hy := (H.low.adapted s hs).mono (ℱ.le _) le_rfl
  have hh := sub_nonneg.mpr hle
  have hi := q₀.forward hs hle ht hA hf hc hb
  have hC := (hf.nn 0).trans (hb _)
  have h₁ := obs_int (P := Q₀) hy (hf.sol H.ha (t-s))
  have hd : Data (Heat.P (t-s) f) := ⟨hf.toBB.propagate _,P_nonneg hf.nn _⟩
  have h₂ := obs_int (P := Q₀) hy hd
  have he ω := obs_near H.ha hf hb hh (Y s ω)
  let e := (t-s)*C^(a-1)
  have hn : 0 ≤ e := by unfold e; positivity
  rw [show 2*(t-s)*C^(a-1)*(Q₀).real A = (Q₀).real A*(2*e) by unfold e; ring]
  have hl : (∫ ω in A, observe (Y s ω) (Heat.P (t-s) f) - 2*e ∂Q₀) ≤
      ∫ ω in A, exp (-e)*observe (Y s ω) (functionV a f (t-s)) ∂Q₀ := by
    apply integral_mono (h₂.integrableOn.sub (integrable_const _)) (h₁.integrableOn.const_mul _)
    intro ω
    obtain ⟨h₃,h₄⟩ := obs_mem (Y s ω) (hf.sol H.ha (t-s))
    apply le_trans _ (mul_le_mul_of_nonneg_right (one_sub_le_exp_neg e) h₃)
    change observe _ _ - 2*e ≤ _
    linarith [(he ω).1,mul_le_of_le_one_right hn h₄]
  have hu : (∫ ω in A, observe (Y s ω) (functionV a f (t-s)) ∂Q₀) ≤
      ∫ ω in A, observe (Y s ω) (Heat.P (t-s) f) + 2*e ∂Q₀ :=
    integral_mono h₁.integrableOn (h₂.integrableOn.add (integrable_const _)) (fun ω => (he ω).2)
  rw [integral_sub h₂.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul,
    integral_const_mul] at hl
  rw [integral_add h₂.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul] at hu
  rw [abs_le]
  constructor
  · linarith only [hl.trans hi.1]
  · linarith only [hi.2.trans hu]
end Share

def sensor (Y : Path Ω) (T : ℝ) (f : ℝ → ℝ) (s : ℝ) (ω : Ω) :=
  observe (Y s ω) (Heat.P (T-s) f)

lemma heat_continuous (hf : BB f) (hc : Continuous f) (t) : Continuous (Heat.P t f) := by
  obtain ⟨C,hC⟩ := hf.bound
  exact continuous_of_dominated (F := fun x y => f (x + √t*y)) (bound := fun _ => C)
    (fun x => (hf.integral t x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hC _)
    (integrable_const _) (ae_of_all _ fun _ => hc.comp (by fun_prop))

omit m in
lemma sensor_mem (Y : Path Ω) (hf : Data f) (T r ω) :
    sensor Y T f r ω ∈ Icc (0:ℝ) 1 :=
  obs_mem _ ⟨hf.toBB.propagate _,P_nonneg hf.nn _⟩

omit m in
lemma sensor_square (Y : Path Ω) (T f r) :
    (fun ω => sensor Y T f r ω ^ 2) = sensor Y T (fun y => 2*f y) r := by
  funext ω
  have h : Heat.P (T-r) (fun y => 2*f y) = fun y => 2*Heat.P (T-r) f y := funext (P_scale _ _ _)
  simp only [sensor,observe,h,eval_scale,sq,← exp_add]
  congr 1
  ring

namespace Share
variable (q₀ : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
include q₀

lemma sensor_diff (hs : 0 ≤ s) (hle : s ≤ t) (ht : t ≤ T) (hT : T ≤ 1)
    (hA : MeasurableSet[ℱ s] A) (hf : Data f) (hc : Continuous f) (hb : ∀ y, f y ≤ C) :
    |(∫ ω in A, sensor Y T f t ω ∂Q₀) -
      ∫ ω in A, sensor Y T f s ω ∂Q₀| ≤ 2*(t-s)*C^(a-1)*(Q₀).real A := by
  have hd : Data (Heat.P (T-t) f) := ⟨hf.toBB.propagate _,P_nonneg hf.nn _⟩
  have hi := q₀.drift hs hle (ht.trans hT) hA hd (heat_continuous hf.toBB hc _)
    (heat_cap hf hb (T-t))
  have he : Heat.P (t-s) (Heat.P (T-t) f) = Heat.P (T-s) f := by
    ext y
    rw [semigroup hf.toBB (sub_nonneg.mpr hle) (sub_nonneg.mpr ht),show t-s+(T-t) = T-s by ring]
  rw [he] at hi
  exact hi

end Share
end StableHeat.Growth
