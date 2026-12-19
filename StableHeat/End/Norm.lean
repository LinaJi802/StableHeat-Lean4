import StableHeat.Absorb.Barrier

/-! At fixed times use the weighted absolute difference of the two
smoothed finite measures. Its integral vanishes exactly when the heat
profiles coincide almost everywhere. -/
noncomputable section
namespace StableHeat.Physical
open Real Set Filter Topology MeasureTheory SPDE Heat Bands Jump
variable (q : Tune) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s h T : ℝ} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

def size (T : ℝ) := unitCap T * spatialWeight.real univ
def normPair (T : ℝ) (X Y : Path Ω) (s h : ℝ) (z : Ω × ℝ) :=
  ratio T (s+h) z.2 * |heat X s h z.2 z.1-heat Y s h z.2 z.1|
def normAt (T : ℝ) (X Y : Path Ω) (s h : ℝ) (ω : Ω) :=
  ∫ x, normPair T X Y s h (ω,x) ∂spatialWeight
def distance (T : ℝ) (P : Measure Ω) (X Y : Path Ω) (s h : ℝ) :=
  ∫ ω, normAt T X Y s h ω ∂P

lemma size_nn (T) : 0 ≤ size T := mul_nonneg (unitCap_pos _).le measureReal_nonneg
omit m in
lemma normAt_nn (T) (X Y : Path Ω) (s h ω) : 0 ≤ normAt T X Y s h ω :=
  integral_nonneg fun _ => mul_nonneg (ratio_pos _ _ _).le (abs_nonneg _)

lemma distance_nn (T) (P : Measure Ω) (X Y s h) : 0 ≤ distance T P X Y s h :=
  integral_nonneg (normAt_nn _ _ _ _ _)

lemma sub_slice {f g : ℝ → ℝ} (hf : Slice f) (hg : Slice g) : Slice (fun x => |f x-g x|) :=
  ⟨continuous_abs.measurable.comp (hf.meas.sub hg.meas),fun _ => abs_nonneg _,
    (hf.int.sub hg.int).abs⟩

omit m in
lemma norm_budget (T) (X Y : Path Ω) (s) (hh : 0 < h) (ω) :
    Budget spatialWeight (fun x => normPair T X Y s h (ω,x)) (mass (X s ω)+mass (Y s ω)) := by
  obtain ⟨hf,he⟩ := state_slice hh (X s ω)
  obtain ⟨hg,hj⟩ := state_slice hh (Y s ω)
  rw [← he,← hj]
  have hu := sub_slice hf hg
  refine (slice_budget hu T (s+h)).bigger ?_
  unfold SPDE.total
  rw [← integral_add hf.int hg.int]
  exact integral_mono hu.int (hf.int.add hg.int) (fun _ => sub_sum (hf.nn _) (hg.nn _))

lemma distance_budget (T) (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : 0 ≤ s) (hh : 0 < h) : Budget P (normAt T X Y s h) (2*mass μ) := by
  have hf := mM (S := Ω × ℝ) (((hx.adapted s hs).mono (ℱ.le _) le_rfl).comp measurable_fst)
    (measurable_const (a := h)) measurable_snd
  have hg := mM (S := Ω × ℝ) (((hy.adapted s hs).mono (ℱ.le _) le_rfl).comp measurable_fst)
    (measurable_const (a := h)) measurable_snd
  have hm : Measurable (normPair T X Y s h) := (mratio T measurable_const measurable_snd).mul
    (continuous_abs.measurable.comp (hf.sub hg))
  exact (mass_pair hx hy hs).mono hm.stronglyMeasurable.integral_prod_right'.measurable
    (ae_of_all _ (normAt_nn _ _ _ _ _)) (ae_of_all _ fun ω => (norm_budget T X Y s hh ω).le)

omit m in
lemma norm_compare (X Y : Path Ω) (hs : 0 ≤ s) (hh : 0 < h) (ht : s+h ≤ T+1) (ω) :
    profile q T X Y s h ω ≤ normAt T X Y s h ω ∧
      normAt T X Y s h ω ≤ profile q T X Y s h ω + q.δ*size T := by
  have hn := (norm_budget T X Y s hh ω).int
  have hi := (local_budget q T X Y s hh ω).int
  refine ⟨integral_mono hi hn (fun x => mul_le_mul_of_nonneg_left
    (q.φ_le _ (amount_nn X Y s hh x ω)) (ratio_pos _ _ _).le),?_⟩
  have hc : Integrable (fun _ => unitCap T*q.δ) spatialWeight := integrable_const _
  refine (integral_mono hn (hi.add hc) ?_).trans_eq ?_
  · intro x
    have hp := mul_le_mul_of_nonneg_left
      (q.abs_le_φ (heat X s h x ω-heat Y s h x ω) (amount_nn X Y s hh x ω)) (ratio_pos T (s+h) x).le
    rw [mul_add] at hp
    exact hp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (ratio_bound ⟨add_nonneg hs hh.le,ht⟩ x) q.dp.le))
  · rw [integral_add' hi hc,integral_const,smul_eq_mul,size]
    exact congrArg (_ + ·) (by ring)

theorem compare (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : 0 ≤ s) (hh : 0 < h) (ht : s+h ≤ T+1) :
    score q T P X Y s h ≤ distance T P X Y s h ∧
      distance T P X Y s h ≤ score q T P X Y s h + q.δ*size T := by
  obtain ⟨hi,he⟩ := score_eq q T hx hy hs hh
  have hn := (distance_budget T hx hy hs hh).int
  rw [he]
  have hc : Integrable (fun _ => q.δ*size T) P := integrable_const _
  exact ⟨integral_mono hi hn fun ω => (norm_compare q X Y hs hh ht ω).1,
    (integral_mono hn (hi.add hc) fun ω => (norm_compare q X Y hs hh ht ω).2).trans_eq
      (by rw [integral_add' hi hc,integral_const,probReal_univ,one_smul])⟩

end StableHeat.Physical
