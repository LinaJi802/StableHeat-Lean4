import checks.OpenLawTilt

noncomputable section
namespace StableHeat.Cut.WindowLimit
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Joint (spanTime strip panel Lone pack push)
open Manuscript.Mesh (Timeline time_distance timePack timePack_coe timePack_meas)
open scoped Manuscript.Mesh Joint
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {u v : Timeline 1} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {Z : Ω → Timeline 1}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State}
local notation "p₀" => StableHeat.p

lemma remove_scale {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Icc (0:ℝ) 1) (hk : 0 < k)
    (hm : 0 < m) (ht : Tendsto w₀ atTop (𝓝 m))
    (h : ENNReal.ofReal (k*(x*m)) ≤
      liminf (fun n => ENNReal.ofReal (k*(p n*w₀ n))) atTop) :
    x ≤ liminf p atTop := by
  have hu := isBoundedUnder_of_eventually_le (f := atTop)
    (u := p) (Eventually.of_forall fun n => (hp n).2)
  have hl := isBoundedUnder_of_eventually_ge (f := atTop)
    (u := p) (Eventually.of_forall fun n => (hp n).1)
  refine (le_liminf_iff hu.isCoboundedUnder_ge hl).mpr fun y hy => ?_
  by_cases h₀ : y < 0
  · exact .of_forall fun n => h₀.trans_le (hp n).1
  have hx : 0 < x := (not_lt.mp h₀).trans_lt hy
  obtain ⟨z,hyz,hzx⟩ := exists_between
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hy hm) hk)
  have he := eventually_lt_of_lt_liminf (((ENNReal.ofReal_lt_ofReal_iff
    (show 0 < k*(x*m) by positivity)).mpr hzx).trans_le h)
  filter_upwards [he, ((ht.const_mul y).const_mul k).eventually (gt_mem_nhds hyz),
    ht.eventually (lt_mem_nhds hm)] with n hn h₁ h₂
  exact (mul_lt_mul_iff_left₀ h₂).mp ((mul_lt_mul_iff_right₀ hk).mp
    (h₁.trans (lt_of_not_ge fun he' => hn.not_ge (ENNReal.ofReal_le_ofReal he'))))

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.remove_scale

