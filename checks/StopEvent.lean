import checks.BeforeExit

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The measurable hitting set includes the random endpoint separately.
Only the strict pre-exit interval needs versions of both tests. -/
variable {I : Type*} [MeasurableSpace I] {P : Measure I}
    {E : I → ℝ} {Y K : I → ℝ → ℝ}

def touch (l : ℝ) (E : I → ℝ) (B Z : I × ℝ → ℝ) : Set (I × ℝ) :=
  {p | p.2 = E p.1 ∨ p.2 ∈ Ico (l/2) (E p.1) ∧
    (9*p.2 ≤ B p ∨ p.2/4 ≤ Z p)}

lemma touch_meas {B Z : I × ℝ → ℝ} (he : Measurable E) (hb : Measurable B)
    (hz : Measurable Z) (l) : MeasurableSet (touch l E B Z) :=
  (measurableSet_eq_fun measurable_snd (he.comp measurable_fst)).union
    (((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (he.comp measurable_fst))).inter
      ((measurableSet_le (measurable_const.mul measurable_snd) hb).union
        (measurableSet_le (measurable_snd.div_const _) hz)))

omit [MeasurableSpace I] in
lemma touch_spec {B Z : I × ℝ → ℝ} {w : I} {u v : ℝ → ℝ}
    (H : StartRule l (E w) u v)
    (hb : ∀ t ∈ Ico (l/2) (E w), B (w,t) = u t)
    (hz : ∀ t ∈ Ico (l/2) (E w), Z (w,t) = v t) (r) :
    stopped l (E w) u v < r ↔ ∃ t < r, (w,t) ∈ touch l E B Z := by
  let T := stopped l (E w) u v
  constructor
  · intro ht
    refine ⟨T,ht,?_⟩
    rcases H.range.2.eq_or_lt with he|he
    · exact Or.inl he
    obtain ⟨h₁,h₂⟩ := H.least.1.resolve_left he.ne
    have hp : T ∈ Ico (l/2) (E w) := ⟨h₁,he⟩
    exact Or.inr ⟨hp,by rw [hb _ hp,hz _ hp]; exact h₂⟩
  rintro ⟨t,ht,(he|⟨hv,hc⟩)⟩
  · exact H.range.2.trans_lt (he.symm.trans_lt ht)
  rw [hb t hv,hz t hv] at hc
  exact (H.least.2 (Or.inr ⟨hv.1,hc⟩)).trans_lt ht

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.touch_meas
#print axioms StableHeat.Growth.Sampling.touch_spec

