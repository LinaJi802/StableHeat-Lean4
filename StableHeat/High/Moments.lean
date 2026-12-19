import StableHeat.High.Trim

/-! Two auxiliary truncated moments used at a fixed spatial position
and a fixed density time. -/
noncomputable section
namespace StableHeat.Jump
open Set Real Filter Topology MeasureTheory SPDE Bands
variable {a δ B C : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {f v : Ω → ℝ}

def lowerCost (a C : ℝ) := Bands.factor (1/2) (sourceExp a)*(C*2^(a-1))
def upperCost (a C : ℝ) := Bands.factor 2 (tailExp a)*(C*2^Qr a)
lemma lowerCost_pos (ha : a ∈ Ioo (1:ℝ) 2) (hC : 0 < C) : 0 < lowerCost a C :=
  mul_pos (Bands.factor_pos (rpow_lt_one (by norm_num) (by norm_num) (source_pos ha)))
    (by positivity)
lemma upperCost_pos (ha : a ∈ Ioo (1:ℝ) 2) (hC : 0 < C) : 0 < upperCost a C :=
  mul_pos (Bands.factor_pos (rpow_lt_one_of_one_lt_of_neg (by norm_num) (tail_neg ha)))
    (by positivity)

omit [IsFiniteMeasure P] in
lemma lower_dust (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < δ) (hb : δ ≤ B) (hC : 0 < C)
    (hf : Measurable f) (hn : ∀ ω, 0 ≤ f ω)
    (hv : Measurable v) (hp : ∀ ω, 0 ≤ v ω)
    (he : ∀ t ≥ δ, Budget P (fun ω => below t (f ω) (v ω)) (C*t^(1+Qr a))) :
    Budget P (fun ω => trim a δ B (f ω)*v ω) (lowerCost a C*δ^a*B^sourceExp a) := by
  let k t ω := trim a δ t (f ω)*v ω
  have hk (t) (ht' : 0 < t) : Budget P (k t) (δ*C*t^(1+Qr a)) := by
    have hnn : 0 ≤ᵐ[P] k t := ae_of_all _ fun ω => mul_nonneg (trim_nn _ _ hd.le (hn ω)) (hp ω)
    by_cases ht : δ ≤ t
    · have hi := (he t ht).scale hd.le
      rw [mul_assoc]
      refine hi.mono ((mtrim a δ t hf).mul hv) hnn (ae_of_all _ fun ω => ?_)
      dsimp only [k,trim,below]
      rw [ite_eq_left ht]
      split
      · exact mul_le_mul_of_nonneg_right (dust_bound ha.1 hd _) (hp ω)
      · simp
    · have hz : k t = fun _ => 0 := by ext; simp [k,trim,ht]
      rw [hz]
      refine ⟨ae_of_all _ fun _ => le_rfl,integrable_zero _ _ _,?_⟩
      rw [integral_zero]
      exact mul_nonneg (mul_pos hd hC).le (rpow_nonneg (by positivity) _)
  let L t := ∫ w, k t w ∂P
  have hu (t) (ht : t ∈ Ioc 0 B) : L t ≤ δ*C*t^(1+Qr a) := (hk t ht.1).le
  have hstep (t) (ht : t ∈ Ioc 0 B) :
      L t ≤ L (t/2)+(C*2^(a-1)*δ^a)*t^sourceExp a := by
    have ht' := ht.1
    by_cases h : δ ≤ t
    · have hj := (he t h).scale (by positivity : 0 ≤ δ^a*(t/2)^(1-a))
      refine (integral_mono (hk t ht').int ((hk (t/2) (half_pos ht')).int.add hj.int)
        (fun ω => trim_step ha.1 hd (hn _) h (hp _))).trans ?_
      rw [integral_add' (hk (t/2) (half_pos ht')).int hj.int]
      refine add_le_add le_rfl (hj.le.trans_eq ?_)
      rw [div_rpow ht'.le (by norm_num),show a-1 = -(1-a) by ring,
        rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        show sourceExp a = 1-a+(1+Qr a) by unfold sourceExp; ring,rpow_add ht' (1-a) (1+Qr a)]
      ring
    · have hz : L t = 0 := by simp [L,k,trim,h]
      rw [hz]
      exact add_nonneg (integral_nonneg_of_ae (hk _ (half_pos ht')).nn) (by positivity)
  refine ⟨(hk B (hd.trans_le hb)).nn,(hk B (hd.trans_le hb)).int,?_⟩
  refine (low_iteration (hd.trans_le hb) (by positivity) (source_pos ha)
    (add_pos zero_lt_one (Q_pos ha)) hu hstep).trans_eq ?_
  unfold lowerCost; ring

lemma upper_dust (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < B) (hC : 0 < C)
    (hf : Measurable f) (he : ∀ t > 0, P.real {ω | 0 < f ω ∧ f ω ≤ t} ≤ C*t^Qr a) :
    Budget P (fun ω => high (1-a) B (f ω)) (upperCost a C*B^tailExp a) := by
  have hw (t : ℝ) (ht : 0 < t) : P.real (band f t) ≤ C*t^Qr a :=
    (measureReal_mono (show band f t ⊆ {ω | 0 < f ω ∧ f ω ≤ t} from
      fun _ hz => ⟨(half_pos ht).trans hz.1,hz.2⟩)).trans (he t ht)
  have h : Windows P f B (Qr a) 0 C := by
    refine ⟨hf,fun _ ht => hw _ (hb.trans_le ht),fun t ht => ?_⟩
    rw [rpow_zero,mul_one]
    exact (hw _ ht.1).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow ht.1.le ht.2 (Q_pos ha).le) hC.le)
  have hh : 1-a+Qr a = tailExp a := by unfold tailExp; ring
  refine ⟨ae_of_all _ fun _ => high_nn hb.le _ _,high_int hf (sub_nonpos.mpr ha.1.le) hb,?_⟩
  have ht := h.high_bound hb hC.le (sub_neg.mpr ha.1) (hh.trans_lt (tail_neg ha)) le_rfl
  rw [hh] at ht
  exact ht

end StableHeat.Jump
