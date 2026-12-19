import checks.JumpChain
import StableHeat.Pack.Roster

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ}


def value (a d : ℝ) (μ : State) (F : ℝ → ℝ → ℝ) (ω : World) (r : ℝ) :=
  transform (F r) (state a d μ r ω)

def post (a d : ℝ) (μ : State) (T : ℝ) (F : ℝ → ℝ → ℝ) (ω : World) (p : Mark) :=
  value a d μ F ω p.1 * (1 - exp (reward a d μ 0 T F ω p))

def velocity (a d : ℝ) (μ : State) (F G : ℝ → ℝ → ℝ) (ω : World) (r : ℝ) :=
  value a d μ F ω r * slope a d F G (fun v => state a d μ v ω) r

lemma restrict_test (hm : Moving T F G) (ht : t ≤ T) : Moving t F G :=
  ⟨hm.bb,hm.bb',fun ν s => (hm.cont ν s).mono (Icc_subset_Icc_right ht),
    fun ν s => (hm.cont' ν s).mono (Icc_subset_Icc_right ht),
    fun ν s r hr => hm.deriv ν s r ⟨hr.1,hr.2.trans_le ht⟩⟩

lemma unique_times (hw : Good a d μ ω) (T) :
    InjOn Prod.fst (hw.points T : Set Mark) := by
  intro p hp q hq he
  refine Selection.distinct_time (hw.mem.mp hp).2 (hw.mem.mp hq).2 ?_ he
  by_contra hn
  have hh : ∀ᵐ p ∂N ω, N ω (level p.1) = 1 := hw.marks.mono fun _ h => h.2.1.2
  exact hw.has_atom hp (measure_mono_null (singleton_subset_iff.mpr hn) (ae_iff.mp hh))

lemma path (ha : 0 < a) (hd : 0 ≤ d) (hw : Good a d μ ω) (hT : 0 ≤ T)
    (hm : Moving T F G) :
    IntegrableOn (velocity a d μ F G ω) (Ioc 0 T) ∧
    value a d μ F ω T - value a d μ F ω 0 + (∫ r in Ioc 0 T, velocity a d μ F G ω r) =
      ∑ p ∈ hw.points T, post a d μ T F ω p := by
  refine chain (hw.points T) (reward a d μ 0 T F ω) (Y := fun r => eval (state a d μ r ω) (F r))
    hT (unique_times hw T) (fun _ h => hw.supported h) (hw.line ha hd hm le_rfl hT).int ?_
  intro t ht
  rw [(hw.line ha hd (restrict_test hm ht.2) le_rfl ht.1).inc]
  congr 1
  have sub : hw.points t ⊆ hw.points T := by
    intro p hp
    exact hw.mem.mpr ⟨live_mono a d μ ω ht.2 (hw.mem.mp hp).1,(hw.mem.mp hp).2⟩
  rw [Finset.sum_subset sub (f := reward a d μ 0 t F ω) (by
    intro p hp hn
    exact ite_eq_right fun h => hn (hw.mem.mpr ⟨⟨h,(hw.mem.mp hp).1.2⟩,(hw.mem.mp hp).2⟩))]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hx := hw.supported hp
  simp [reward,hx,hx.1]

lemma post_sum (hw : Good a d μ ω)
    (hi : Integrable (post a d μ T F ω) (N ω)) :
    sumN (post a d μ T F) ω = ∑ p ∈ hw.points T, post a d μ T F ω p := by
  have he : ∀ᵐ p ∂N ω, p ∉ hw.points T → post a d μ T F ω p = 0 := by
    filter_upwards [hw.marks] with p hp
    intro hn
    by_cases ht : p.1 ∈ Ioc 0 T
    · have hb : bill a d μ ω p = 0 := not_ne_iff.mp fun hb =>
        hn (hw.mem.mpr ⟨⟨ht,pos_iff_ne_zero.mpr hb⟩,hp.2.1.1⟩)
      simp [post,reward,size,hb]
    · simp [post,reward,ht]
  rw [sumN,← setIntegral_eq_integral_of_ae_compl_eq_zero (s := (hw.points T : Set Mark)) he,
    setIntegral_finset _ hi.integrableOn]
  apply Finset.sum_congr rfl
  intro p hp
  simp [measureReal_def,(hw.mem.mp hp).2]

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.path
#print axioms StableHeat.Cut.Laplace.post_sum

