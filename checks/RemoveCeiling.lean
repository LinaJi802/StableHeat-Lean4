import checks.SuccessConstants

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

/-- The artificial ceiling used to justify the product estimate will run
to infinity. It does not enter either the success event or its bound. -/
def levelUp (H : Target) (n : ℕ) : Target :=
  { H with K := (n:ℝ)+1, hk := by positivity }

def necessary (H : Target) (a d x y s T : ℝ) (i : ℕ) (u v : States) :=
  ⋃ n, (levelUp H n).need a d x y s T i u v

lemma need_mono (H : Target) (a d x y s T i u v) :
    Monotone (fun n => (levelUp H n).need a d x y s T i u v) := by
  intro n k hnk w hw
  change w ∈ (levelUp H n).need a d x y s T i u v at hw
  change w ∈ (levelUp H k).need a d x y s T i u v
  have hn : (levelUp H n).K ≤ (levelUp H k).K :=
    add_le_add_left (Nat.cast_le.mpr hnk) _
  by_cases hs : H.pause i ≤ s
  · rw [Target.need,ite_eq_left (show (levelUp H n).pause i ≤ s from hs)] at hw
    rw [Target.need,ite_eq_left (show (levelUp H k).pause i ≤ s from hs)]
    exact hw
  rw [Target.need,ite_eq_right (show ¬ (levelUp H n).pause i ≤ s from hs)] at hw
  rw [Target.need,ite_eq_right (show ¬ (levelUp H k).pause i ≤ s from hs)]
  refine ⟨⟨mem_iInter.mpr ?_,hw.1.2⟩,hw.2⟩
  intro l j hj
  have h := (mem_iInter.mp hw.1.1 l) j hj
  exact ⟨⟨h.1.1.trans hn,h.1.2⟩,⟨h.2.1.trans hn,h.2.2⟩⟩

theorem necessary_bound (H : Target) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (ht : 1/2 ≤ T) (hs : 0 ≤ s)
    (hr : grid i < Selection.distance s (y-x)) :
    H.level i * ((base a).real (necessary H a d x y s T i u v) * H.floor) ≤
      4 * exp 1 * (net u * net v) := by
  have he := ((ENNReal.tendsto_toReal (measure_ne_top (base a) _)).comp
      (tendsto_measure_iUnion_atTop (μ := base a) (need_mono H a d x y s T i u v)))
  exact le_of_tendsto ((he.mul_const H.floor).const_mul (H.level i))
    (.of_forall fun n => (levelUp H n).need_bound ha hd hu hv ht hs hr)

lemma bounded_net (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (u : States) (T : ℝ) :
    ∀ᵐ w ∂base a, ∃ b : ℝ, ∀ t ∈ Icc 0 T, net (evolve a d u t w) ≤ b := by
  have hr := zero_lt_one.trans ha.1
  filter_upwards [good ha hd u.1,good ha hd u.2] with w hx hy
  have he := ((hx.cadlag hr hd.le).continuous_comp mass_cont).sub
    ((hy.cadlag hr hd.le).continuous_comp mass_cont)
  obtain ⟨b,hb⟩ := (isBounded_image_of_isCadlag_of_isCompact he
    (isCompact_Icc (a := 0) (b := T))).bddAbove
  refine ⟨b,fun t ht => ?_⟩
  have hv := hb (mem_image_of_mem _ ht)
  simpa only [Pi.sub_apply,Function.comp_apply,max_eq_left ht.1] using! hv

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.necessary_bound
#print axioms StableHeat.Cut.Concentration.bounded_net

