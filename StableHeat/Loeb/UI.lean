import StableHeat.Loeb.Fatou

/-! Uniform integrability as uniform approximation in mean by bounded variables. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {X Y : ℕ → Ω → ℝ} {x y : Sample Ω → ℝ} {C ε : ℝ}


def UI (P : Measure Ω) (X : ℕ → Ω → ℝ) :=
  (∀ n, Measurable (X n)) ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n, Budget P (fun ω => max (|X n ω| -C) 0) ε

namespace UI
variable {b : ℝ}

omit [IsProbabilityMeasure P] in
lemma meas (h : UI P X) (n) : Measurable (X n) := h.1 n

lemma bound (h : UI P X) : ∃ C, ∀ n, Budget P (fun ω => |X n ω|) C := by
  obtain ⟨c,hc,he⟩ := h.2 1 one_pos
  refine ⟨_,fun n => ((he n).add (Budget.constant P hc)).mono (mabs h.meas n)
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun ω => ?_)⟩
  exact (sub_le_iff_le_add.mp (le_max_left _ _))

lemma int (h : UI P X) (n) : Integrable (X n) P := by
  obtain ⟨_,hb⟩ := h.bound
  exact (hb n).int.mono' (h.meas n).aestronglyMeasurable (ae_of_all _ fun _ => (norm_eq_abs _).le)

lemma tracks (h : UI P X) : Tracks P X (st X) := by
  obtain ⟨C,hb⟩ := h.bound
  exact tracks_st h.meas h.int (fun n => (hb n).le)

lemma st_int (h : UI P X) (ht : Tracks P X x) (hx : Measurable x) :
    Integrable x (law P) := by
  obtain ⟨C,hb⟩ := h.bound
  exact (ht.integrable h.meas hx h.int (fun n => (hb n).le)).1

omit [IsProbabilityMeasure P] in
lemma of_approx (hm : ∀ n, Measurable (X n))
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∃ F : ℕ → Ω → ℝ,
      (∀ n ω, |F n ω| ≤ C) ∧ ∀ n, Budget P (fun ω => |X n ω - F n ω|) ε) : UI P X := by
  refine ⟨hm,fun ε he => ?_⟩
  obtain ⟨C,hC,F,hF,hb⟩ := h ε he
  refine ⟨C,hC,fun n => (hb n).mono (((mabs hm n).sub measurable_const).max measurable_const)
    (ae_of_all _ fun _ => le_max_right _ _) (ae_of_all _ fun ω => ?_)⟩
  exact max_le ((sub_le_sub_left (hF n ω) _).trans (abs_sub_abs_le_abs_sub _ _)) (abs_nonneg _)

omit [IsProbabilityMeasure P] in
lemma mono (h : UI P X) (hm : ∀ n, Measurable (Y n))
    (he : ∀ n, ∀ᵐ ω ∂P, |Y n ω| ≤ |X n ω|) : UI P Y := by
  refine ⟨hm,fun ε hε => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.2 ε hε
  exact ⟨C,hC,fun n => (hb n).mono (((mabs hm n).sub measurable_const).max measurable_const)
    (ae_of_all _ fun _ => le_max_right _ _) ((he n).mono fun _ hh =>
      max_le_max (sub_le_sub hh le_rfl) le_rfl)⟩


omit [IsProbabilityMeasure P] in
lemma absUI (h : UI P X) : UI P (fun n ω => |X n ω|) :=
  h.mono (mabs h.meas) fun _ => ae_of_all _ fun _ => (abs_abs _).le

omit [IsProbabilityMeasure P] in
lemma add (h : UI P X) (k : UI P Y) : UI P (fun n ω => X n ω + Y n ω) := by
  have hm := fun n => (h.meas n).add (k.meas n)
  refine ⟨hm,fun ε hε => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.2 _ (half_pos hε)
  obtain ⟨D,hD,hd⟩ := k.2 _ (half_pos hε)
  refine ⟨C+D,add_nonneg hC hD,fun n =>
    (((hb n).add (hd n)).bigger (add_halves ε).le).mono
      (((mabs hm n).sub measurable_const).max measurable_const)
      (ae_of_all _ fun _ => le_max_right _ _) (ae_of_all _ fun ω => ?_)⟩
  dsimp only
  exact max_le (by linarith [abs_add_le (X n ω) (Y n ω),le_max_left (|X n ω| -C) 0, le_max_left (|Y n ω| -D) 0]) (add_nonneg (le_max_right _ _) (le_max_right _ _))

omit [IsProbabilityMeasure P] in
lemma mul_const (h : UI P X) (b : ℝ) : UI P (fun n ω => b * X n ω) := by
  have hm := fun n => measurable_const (a := b) |>.mul (h.meas n)
  refine ⟨hm,fun ε hε => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.2 _ (div_pos hε (show 0 < |b|+1 by positivity))
  refine ⟨|b| *C,mul_nonneg (abs_nonneg _) hC,fun n =>
    (((hb n).scale (c := |b|+1) (by positivity)).bigger
      (mul_div_cancel₀ ε (show |b|+1 ≠ 0 by positivity)).le).mono
      (((mabs hm n).sub measurable_const).max measurable_const)
      (ae_of_all _ fun _ => le_max_right _ _) (ae_of_all _ fun ω => ?_)⟩
  dsimp only
  rw [abs_mul,← mul_sub]
  have hp : 0 ≤ max (|X n ω| - C) 0 := le_max_right _ _
  have hh := mul_le_mul_of_nonneg_left (le_max_left (|X n ω| -C) 0) (abs_nonneg b)
  exact max_le (by linarith) (mul_nonneg (by positivity) hp)

omit [IsProbabilityMeasure P] in
lemma sub (h : UI P X) (k : UI P Y) : UI P (fun n ω => X n ω - Y n ω) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.mul_const (-1))

end UI
end StableHeat.Loeb
