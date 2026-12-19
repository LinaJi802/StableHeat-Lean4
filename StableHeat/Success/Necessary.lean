import StableHeat.Success.Single

/-! Necessary tests for joint success on the common future after the later point. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

variable {B D R K δ : ℝ} {F G : ℝ → World → ℝ}

variable {Y Z : ℝ → ℝ} {W₁ W₂ : Finset ℝ} {n l : ℕ}

variable {u v : State × State} {E : Set World}

variable {X Y₀ : ℝ → States}
variable {H : Target}

variable {Ω : Type*} [MeasurableSpace Ω] {U V₀ : Ω → States} {w : Ω → World}

lemma mprivacy (a d) (hu : Measurable U) (hw : Measurable w)
    (hf : BB f) (K t) :
    MeasurableSet {i | inside f K (evolve a d (U i) t (w i))} := by
  have hm := mwalk a d hu hw (measurable_const (a := t))
  exact (measurableSet_le (mnet hm) measurable_const).inter (measurableSet_le (mnet hm)
    (measurable_const.mul (((eval_meas hf).comp hm.fst).sub ((eval_meas hf).comp hm.snd))))

lemma malert (a d) (hu : Measurable U) (hv : Measurable V₀) (hw : Measurable w)
    (hf : BB f) (hg : BB g) (K T z h t) :
    MeasurableSet {i | w i ∈ alert a d (U i) (V₀ i) f g K T z h t} := by
  simp only [alert,mem_ofPred_eq]
  simp only [ofPred_and]
  refine MeasurableSet.inter (MeasurableSet.inter ?_
    (measurableSet_le measurable_const (mnet (mwalk a d hu hw measurable_const))))
    (measurableSet_le measurable_const (mnet (mwalk a d hv hw measurable_const)))
  simp only [safePair,mem_iInter,clear,mem_ofPred_eq]
  simp only [ofPred_forall,ofPred_and]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
    (mprivacy a d hu hw hf _ _).inter (mprivacy a d hv hw hg _ _)

lemma evolve_zero (a d u ω) : evolve a d u 0 ω = u := by simp [evolve,state_zero]

namespace Target
def pause (H : Target) (i) := dwell H.b H.δ (grid i)
def level (H : Target) (i) := H.z*(H.pause i)^H.β
lemma duration (H : Target) (i) : H.pause i ∈ Ioc 0 (1/8) := H.time.duration (Mix.grid_mem i)
lemma level_pos (H : Target) (i) : 0 < H.level i :=
  mul_pos H.hz (rpow_pos_of_pos (H.duration i).1 _)

def need (H : Target) (a d x y s T : ℝ) (i : ℕ) (u v : States) : Set World :=
  if H.pause i ≤ s then {ω | H.level i ≤ net u ∧ H.floor ≤ net (evolve a d v T ω)}
  else alert a d u v (lens (grid i) x) (lens (grid i) y) H.K (H.pause i) (H.level i) H.floor T

lemma mneed (H : Target) (a d x y s T i) (hu : Measurable U) (hv : Measurable V₀) (hw : Measurable w) :
    MeasurableSet {j | w j ∈ H.need a d x y s T i (U j) (V₀ j)} := by
  unfold need
  split
  · exact (measurableSet_le measurable_const (mnet hu)).inter
      (measurableSet_le measurable_const (mnet (mwalk a d hv hw measurable_const)))
  exact malert _ _ hu hv hw (H.hl _ (grid_pos i) x).reg.bb (H.hl _ (grid_pos i) y).reg.bb _ _ _ _ _

lemma required (hs : 0 ≤ s) (ht : 1/2 ≤ T)
    (hx : H.record x (s+T) X) (hy : H.record y T Y₀)
    (h₁ : regularPair X) (h₂ : regularPair Y₀)
    (hu : ∀ r, 0 ≤ r → X (s+r) = evolve a d u r ω) (hv : ∀ r, 0 ≤ r → Y₀ r = evolve a d v r ω)
    (i : ℕ) : ω ∈ H.need a d x y s T i u v := by
  have he := H.duration i
  have ht' : H.pause i ≤ T := he.2.trans (by linarith only [ht])
  have hf := (hy.last ht).1
  rw [hv T (he.1.le.trans ht')] at hf
  have hn : 1/2 ≤ s+T := ht.trans (le_add_of_nonneg_left hs)
  unfold need
  split
  next h =>
    have hm := hu 0 le_rfl
    rw [add_zero,evolve_zero] at hm
    have hl := (hx.mass h₁ ⟨hs,le_add_of_nonneg_right (he.1.le.trans ht')⟩).1
    rw [hm] at hl
    exact ⟨(mul_le_mul_of_nonneg_left (rpow_le_rpow he.1.le h H.hβ.le) H.hz.le).trans hl,hf⟩
  next h =>
    have hm := (hx.mass h₁ ⟨add_nonneg hs he.1.le,add_le_add_right ht' s⟩).1
    rw [hu _ he.1.le] at hm
    refine ⟨⟨?_,(mul_le_mul_of_nonneg_left
      (rpow_le_rpow he.1.le (le_add_of_nonneg_left hs) H.hβ.le) H.hz.le).trans hm⟩,hf⟩
    refine mem_iInter.mpr fun n l hl => ?_
    have hr := tick_mem he.1.le hl
    rw [← hu _ hr.1,← hv _ hr.1]
    have hspan : H.span i = 2*H.pause i := rfl
    exact ⟨hx.inside h₁ hn ⟨add_nonneg hs hr.1,by linarith only [hspan,not_le.mp h,hr.2]⟩,
      hy.inside h₂ ht ⟨hr.1,by linarith only [hr.1,hr.2,hspan]⟩⟩

end Target
end StableHeat.Cut
