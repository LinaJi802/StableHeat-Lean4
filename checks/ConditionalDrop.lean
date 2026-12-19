import checks.OrthogonalRewards

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
open Growth
variable {b L R m₀ : ℝ} {A : Set Ω} {H : Twin N μ η X Y u v}
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j k : ℕ} {δ C c β ε : ℝ} {w : Ω}
variable [IsProbabilityMeasure P] {Q : Measure Ω} {K D d₀ x y : ℝ}
variable {M G U E : ℕ → ℝ}

local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y

def fallAt (X Y : Path Ω) (J i) :=
  logFall (capital X Y) (epoch J (i+1)) (epoch J i)

variable (q : Share H m₀)
include q

theorem drop_at (hi : i < J) (x : ℝ) :
    NullMeasurableSet {w | x < fallAt X Y J i w} Q₀ ∧
    Q₀[({w | x < fallAt X Y J i w}).indicator (fun _ => (1:ℝ)) | ℱ (epoch J (i+1))]
      ≤ᵐ[Q₀] fun _ => exp (-x) :=
  (q.down_conditional (epoch_nn hi) (epoch_anti J (Nat.le_succ i)) (epoch_mem hi.le).2 x).2

lemma drop_probability (hi : i < J) (x : ℝ) :
    (Q₀).real {w | x < fallAt X Y J i w} ≤ exp (-x) := by
  let _ := q.prob
  have he := drop_at q hi x
  have hv := integral_mono_ae integrable_condExp (integrable_const _) he.2
  rwa [integral_condExp (ℱ.le _),integral_indicator₀ he.1,setIntegral_const,smul_eq_mul,
    mul_one,integral_const,probReal_univ,one_smul] at hv

omit m q [IsProbabilityMeasure P] in
lemma fall_bounds (hi : i < J)
    (hp : ∃ z > 0, ∀ r ∈ Icc (0:ℝ) 1, z ≤ Mₜ r w)
    (hs : s ∈ Icc (epoch J (i+1)) (epoch J i)) :
    log (Mₜ (epoch J (i+1)) w / Mₜ s w) ≤ fallAt X Y J i w := by
  obtain ⟨z,hz,h⟩ := hp
  have ht := h _ (epoch_mem hi)
  have hf := Icc_subset_Icc (epoch_nn hi) (epoch_mem hi.le).2
  apply le_csSup _ (mem_image_of_mem _ hs)
  use log (Mₜ (epoch J (i+1)) w / z)
  rintro y ⟨r,hr,rfl⟩
  exact Real.log_le_log (div_pos (hz.trans_le ht) (hz.trans_le (h _ (hf hr))))
    (div_le_div_of_nonneg_left (hz.le.trans ht) hz (h _ (hf hr)))

end StableHeat.Restart

#print axioms StableHeat.Restart.drop_at
#print axioms StableHeat.Restart.drop_probability
#print axioms StableHeat.Restart.fall_bounds

