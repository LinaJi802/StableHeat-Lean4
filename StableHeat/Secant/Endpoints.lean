import StableHeat.Secant.Scale

/-! Two-sided endpoint normalization without an assumed kernel expansion. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


namespace Model
variable (M : Model a)

def top := exp M.fee * (Form.Z*M.B)
lemma top_pos : 0 < M.top := mul_pos (exp_pos _) (mul_pos Form.Z_pos M.b_pos)
def edge := M.top*M.A
lemma edge_pos : 0 < M.edge := mul_pos M.top_pos M.a_pos

lemma upper (H : Hit a ε δ) (hf : Data f) (ht : ε ≤ t) (x) :
    flow a ε δ f t x ≤ M.top * M.H t x := by
  have hs := H.small.1
  have hZ := mul_pos Form.Z_pos M.b_pos
  have he : ∀ y, flow a ε δ f ε y ≤ Form.Z*M.B*M.H ε y := by
    intro y
    rw [mul_assoc]
    exact (H.initial_upper hf _).trans (mul_le_mul_of_nonneg_left
      (M.thin_H hs y) Form.Z_pos.le)
  rw [top,mul_assoc (exp _)]
  exact (H.killed hf hs ht).compare ((M.eig hs ht).scale hs (Form.Z*M.B)) hs ht
    (H.rate hf hs _) (fun r hr y => (mul_pos hZ (M.pos (hs.trans_le hr.1) y)).le) he
    (M.cover hs le_rfl ht (fun r hr => H.floor hf (hs.trans_le hr.1))) x

lemma wide_upper (H : Hit a ε δ) (hf : Data f) (ht : ε ≤ t) (x) :
    flow a ε δ f t x ≤ M.edge * wide (Lambda a) t x := by
  rw [edge,mul_assoc]
  exact (M.upper H hf ht x).trans (mul_le_mul_of_nonneg_left
    (M.H_wide (H.small.1.trans_le ht) x) M.top_pos.le)

lemma floor_sub (H : Hit a ε δ) (ht : ε ≤ t) (hC : 0 ≤ C) :
    Sub ε t (potential a) (fun r y => M.H r y - C * flow a ε δ zero r y) := by
  have hs := H.small.1
  refine ⟨_,(M.eig hs ht).seg.sub ((H.killed data_zero hs ht).scale hs C).seg,?_⟩
  intro r hr y
  have hp := hs.trans_le hr.1
  linarith only [mul_le_mul_of_nonneg_right (H.ceil hp y)
    (mul_nonneg hC (H.nn data_zero hp y))]

lemma barrier (hξ : 0 < b) :
    ∃ C > 0, ∀ {ε δ t}, Hit a ε δ → ε ≤ t → ∀ x,
      M.H t x ≤ C * flow a ε δ zero t x + M.pay*b*wide (Lambda a) t x := by
  obtain ⟨K,hK,hk⟩ := M.cutoff hξ
  let C := K/Form.Z * exp (3*stepC a)
  have hz := Form.Z_pos
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro ε δ t H ht x
  have hs := H.small.1
  have he (y) : M.H ε y - C * flow a ε δ zero ε y ≤ b * wide (Lambda a) ε y := by
    have hh := mul_le_mul_of_nonneg_left (H.initial_lower y) (div_pos hK hz).le
    rw [← mul_assoc,div_mul_cancel₀ _ hz.ne',← mul_assoc] at hh
    linarith only [hh,hk _ hs y]
  exact sub_le_iff_le_add'.mp (M.propagate hs le_rfl ht (M.rate hs _)
    (fun _ hr => base_le M.ha (pulse_pos a hs).le (hs.trans_le hr.1))
    (M.floor_sub H ht hC.le) hξ.le he x)

include M in
lemma lower (R : ℝ) : ∃ c > 0, ∀ {ε δ t}, Hit a ε δ → ε ≤ t → ∀ x,
    |x/√t| ≤ R → c * amp (Lambda a) t ≤ flow a ε δ zero t x := by
  obtain ⟨c,hc,h⟩ := M.compact R
  have hp := M.pay_pos
  obtain ⟨C,hC,he⟩ := M.barrier (show 0 < c/2/M.pay by positivity)
  refine ⟨c/2/C,by positivity,?_⟩
  intro ε δ t H ht x hx
  have ht' := H.small.1.trans_le ht
  have hh := he H ht x
  rw [mul_div_cancel₀ _ hp.ne'] at hh
  rw [div_mul_eq_mul_div,div_le_iff₀' hC]
  linarith only [h _ ht' _ hx,hh,mul_le_mul_of_nonneg_left
    (show wide (Lambda a) t x ≤ amp (Lambda a) t from bell_le _ (by norm_num) ht' x) hc.le]

end Model
end StableHeat.Mix
