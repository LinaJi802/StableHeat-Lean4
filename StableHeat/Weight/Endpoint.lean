import StableHeat.Weight.Param

/-! Weighted endpoint bounds on finite-measure states. The proof only
uses the first moment of the total mass and needs no density at either
deterministic endpoint. -/
noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Bands Jump
variable (q : Tune) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s h : ℝ} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

def score (T : ℝ) (P : Measure Ω) (X Y : Path Ω) (s h : ℝ) :=
  ∫ x, ratio T (s+h) x * reward q P X Y s h x ∂spatialWeight
def priced (T : ℝ) (P : Measure Ω) (a : ℝ) (u v : Density Ω) (s h : ℝ) :=
  ∫ x, ratio T (s+h) x * rate q P a u v s h x ∂spatialWeight
def profile (T : ℝ) (X Y : Path Ω) (s h : ℝ) (ω : Ω) :=
  initial q T (s+h) (fun x => heat X s h x ω) (fun x => heat Y s h x ω)
def costPair (T : ℝ) (X Y : Path Ω) (s h : ℝ) (z : Ω × ℝ) :=
  ratio T (s+h) z.2 * endpoint q X Y s h z.2 z.1

omit m in
lemma endpoint_nn (X Y : Path Ω) (s h x ω) : 0 ≤ endpoint q X Y s h x ω := q.φ_nn _ _

omit m in
lemma endpoint_le (X Y : Path Ω) (s) (hh : 0 < h) (x ω) :
    endpoint q X Y s h x ω ≤ amount X Y s h x ω :=
  value_le q (fun y => heat_nn X s hh y ω) (fun y => heat_nn Y s hh y ω) x

lemma score_nn (P : Measure Ω) (T X Y s h) : 0 ≤ score q T P X Y s h :=
  integral_nonneg fun _ => mul_nonneg (ratio_pos _ _ _).le
    (integral_nonneg (endpoint_nn _ _ _ _ _ _))

lemma priced_nn (P : Measure Ω) (a T) (hu : ∀ s ω y, 0 ≤ u s ω y) (hv : ∀ s ω y, 0 ≤ v s ω y)
    (s) (hh : 0 < h) : 0 ≤ priced q T P a u v s h := by
  apply integral_nonneg
  intro x
  apply mul_nonneg (ratio_pos _ _ _).le
  apply integral_nonneg
  intro ω
  refine integral_nonneg_of_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with p hp
  have hn := A_nn hh (hu s ω) (hv s ω) x
  exact q.rem_nn _ _ hn (add_nonneg hn (mul_nonneg
    (mul_nonneg (heat_pos hh _ _).le (add_nonneg (Dynkin.root_nonneg a (hu _ _ _))
      (Dynkin.root_nonneg a (hv _ _ _)))) hp.le))

lemma mscore (T) (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hs : 0 ≤ s) :
    Measurable (score q T P X Y s) :=
  ((mratio T (measurable_const.add measurable_fst) measurable_snd).mul
    (mreward q hx hy hs measurable_fst measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

lemma mpriced {S : Type*} [MeasurableSpace S] {s h : S → ℝ} (T)
    (P : Measure Ω) [IsProbabilityMeasure P] (a) (hu : Predictable ℱ u) (hv : Predictable ℱ v)
    (hs : Measurable s) (hh : Measurable h) :
    Measurable (fun i => priced q T P a u v (s i) (h i)) :=
  ((mratio T ((hs.add hh).comp measurable_fst) measurable_snd).mul
    (mrate q P a hu hv (hs.comp measurable_fst) (hh.comp measurable_fst)
      measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

lemma mass_pair (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hs : 0 ≤ s) :
    Budget P (fun ω => mass (X s ω)+mass (Y s ω)) (2*mass μ) := by
  obtain ⟨hi,he⟩ := hx.mass_bound hs
  obtain ⟨hj,hf⟩ := hy.mass_bound hs
  refine ⟨ae_of_all _ fun _ => add_nonneg (mass_nn _) (mass_nn _),hi.add hj,?_⟩
  rw [integral_add hi hj,two_mul]
  exact add_le_add he hf

omit m in
lemma local_budget (T) (X Y : Path Ω) (s) (hh : 0 < h) (ω) :
    Budget spatialWeight (fun x => costPair q T X Y s h (ω,x)) (mass (X s ω)+mass (Y s ω)) := by
  obtain ⟨hf,he⟩ := state_slice hh (X s ω)
  obtain ⟨hg,hj⟩ := state_slice hh (Y s ω)
  rw [← he,← hj]
  exact initial_budget q T (s+h) hf hg

lemma pair_budget (T) (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : 0 ≤ s) (hh : 0 < h) :
    Budget (P.prod spatialWeight) (costPair q T X Y s h) (2*mass μ) :=
  Budget.prod ((mratio T measurable_const measurable_snd).mul
    (mendpoint q hx hy hs measurable_const measurable_snd measurable_fst))
      (ae_of_all _ fun _ => mul_nonneg (ratio_pos _ _ _).le (q.φ_nn _ _))
        (mass_pair hx hy hs) (ae_of_all _ (local_budget q T X Y s hh))

lemma score_budget (T) (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : 0 ≤ s) (hh : 0 < h) :
    Budget spatialWeight (fun x => ratio T (s+h) x * reward q P X Y s h x) (2*mass μ) := by
  have hi := (pair_budget q T hx hy hs hh).integrate
  apply hi.transfer
  filter_upwards with x
  simp only [costPair,reward,integral_const_mul]

lemma score_eq (T) (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : 0 ≤ s) (hh : 0 < h) :
    Integrable (profile q T X Y s h) P ∧
    score q T P X Y s h = ∫ ω, profile q T X Y s h ω ∂P := by
  have hi := (pair_budget q T hx hy hs hh).int
  refine ⟨hi.integral_prod_left,?_⟩
  have he := (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
  simp only [costPair,integral_const_mul] at he
  exact he

end StableHeat.Physical
