import StableHeat.Approx.Raw
import StableHeat.Cloud.Compensated

/-! Continuity of compensation in ordinary L¹ on the configuration space. -/
noncomputable section
namespace StableHeat.Cloud
open Real Set MeasureTheory Filter Topology Function Poisson
open scoped ENNReal
variable {a s t : ℝ} {F G : Poisson.Field World} {b : Prop}

lemma aware_plan (h : Plan a (flow a) t s F) : Aware a F := by
  refine ⟨h.measurable,?_,h.int (base a)⟩
  intro ω p q hp
  induction h with
  | zero => rfl
  | @branch s F G B _ hB hf hg ih ik =>
    by_cases hs : s < p.1
    · have he := hB.2 ω q (hs.trans_le hp)
      by_cases hw : ω ∈ B
      · simp [he.mpr hw,hw,ih]
      · simp [mt he.mp hw,hw,ik]
    · by_cases h : mark a ω q ∈ B <;> by_cases h' : ω ∈ B <;>
        simp [h,h',hf.early _ _ (le_of_not_gt hs),hg.early _ _ (le_of_not_gt hs)]
  | cons _ _ _ _ _ ih => simp [ih]

lemma Aware.absolute (h : Aware a F) : Aware a (fun ω p => |F ω p|) :=
  ⟨continuous_abs.measurable.comp h.meas,fun ω p q hp => congrArg _ (h.early ω p q hp),h.int.abs⟩

lemma Aware.L1_raw (h : Aware a F) :
    (∫ ω, |centered a F ω| ∂base a) ≤ 2 * ∫ q, |uncurry F q| ∂coins a := by
  let G := fun ω p => |F ω p|
  have hg : Aware a G := h.absolute
  refine (integral_mono h.centered_int.abs (hg.compensation.2.1.add hg.price_int) fun ω =>
    (abs_sub _ _).trans (add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs)).trans ?_
  rw [integral_add' hg.compensation.2.1 hg.price_int,hg.compensation.2.2,← two_mul]
  exact (congrArg (2 * ·) (integral_prod _ hg.int).symm).le

lemma Aware.dev (h : Aware a F) (k : Aware a G) :
    StableHeat.dev (base a) (centered a F) (centered a G) ≤
    2 * StableHeat.dev (coins a) (uncurry F) (uncurry G) := by
  have he := h.centered_sub k
  let H := fun ω p => F ω p - G ω p
  have hh : Aware a H := h.sub k
  refine le_trans (le_of_eq (show StableHeat.dev (base a) (centered a F) (centered a G) =
      ∫⁻ ω, ENNReal.ofReal |centered a H ω| ∂base a from lintegral_congr_ae
        (he.mono fun ω hw => by dsimp only; rw [Real.eNorm_eq_ofReal_abs]; exact congrArg (fun z => ENNReal.ofReal |z|) hw.symm))) ?_
  have hu := ENNReal.ofReal_le_ofReal hh.L1_raw
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal hh.centered_int.abs (ae_of_all _ fun _ => abs_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hh.int.abs (ae_of_all _ fun _ => abs_nonneg _)] at hu
  simp only [StableHeat.dev,Real.eNorm_eq_ofReal_abs]
  exact hu

end StableHeat.Cloud
