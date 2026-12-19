import StableHeat.Strong.Sequential

/-! A single heat forecast is continuous into space-time L¹ by Scheffé's lemma. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}


lemma scheffe {E : Type*} [MeasurableSpace E] {m : Measure E} {u : ℕ → E → ℝ}
    {v : E → ℝ} (hi : ∀ n, Integrable (u n) m) (hj : Integrable v m)
    (hn : ∀ n x, 0 ≤ u n x) (hv : ∀ x, 0 ≤ v x)
    (hc : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hl : Tendsto (fun n => ∫ z, u n z ∂m) atTop (𝓝 (∫ z, v z ∂m))) :
    Tendsto (fun n => delta m (u n) v) atTop (𝓝 0) := by
  let e := fun n x => max (v x - u n x) 0
  have he (n) : Integrable (e n) m := (hj.sub (hi n)).pos_part
  have ht : Tendsto (fun n => ∫ z, e n z ∂m) atTop (𝓝 (∫ _ : E, (0:ℝ) ∂m)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (he n).1) hj
      (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [norm_eq_abs,abs_of_nonneg (show 0 ≤ e n z from le_max_right _ _)]
      exact max_le (sub_le_self _ (hn _ _)) (hv z)
    · have h := (((hc z).const_sub (v z)).max (tendsto_const_nhds (x := (0:ℝ))))
      rw [sub_self,max_self] at h
      exact h
  rw [integral_zero] at ht
  have hu := (hl.sub_const (∫ z, v z ∂m)).add (ht.const_mul 2)
  rw [sub_self,mul_zero,zero_add] at hu
  refine hu.congr (fun n => ?_)
  rw [← integral_sub (hi n) hj,← integral_const_mul,← integral_add
    (show Integrable (fun z => u n z - v z) m from (hi n).sub hj) ((he n).const_mul 2)]
  exact integral_congr_ae (ae_of_all _ fun z => by dsimp only [e]; grind)

abbrev spanTime (T : ℝ) := volume.restrict (Ioc (0:ℝ) T)
abbrev strip (T : ℝ) := (spanTime T).prod (volume : Measure ℝ)
def panel {Ω : Type*} (u : Density Ω) (w : Ω) (z : ℝ × ℝ) := u z.1 w z.2

open scoped Classical

def block (s : ℝ) (D : Set ℝ) (μ : State) (z : ℝ × ℝ) :=
  if z.1 ∈ D ∩ Ioi s then M (z.1-s) z.2 μ else 0

lemma block_nn (s D μ z) : 0 ≤ block s D μ z := by
  unfold block
  split
  · rename_i h; exact M_nn (sub_pos.mpr h.2) _ _
  exact le_rfl

lemma block_meas {S : Type*} [MeasurableSpace S] {X : S → State} {z : S → ℝ × ℝ}
    (hx : Measurable X) (hz : Measurable z) (s) (hm : MeasurableSet D) :
    Measurable (fun w => block s D (X w) (z w)) :=
  Measurable.ite (hz.fst (hm.inter measurableSet_Ioi))
    (Physical.mM hx (hz.fst.sub measurable_const) hz.snd) measurable_const

lemma block_mass (s D μ t) :
    (∫ x, block s D μ (t,x)) = (D ∩ Ioi s).indicator (fun _ => mass μ) t := by
  by_cases h : t ∈ D ∩ Ioi s
  · simp only [block,ite_eq_left h,indicator_of_mem h]
    exact (Physical.state_slice (sub_pos.mpr h.2) μ).2
  · simp [block,h]

lemma block_int (T s) (hD : MeasurableSet D) (μ) :
    Integrable (block s D μ) (strip T) := by
  have hm : Measurable (block s D μ) := block_meas measurable_const measurable_id' s hD
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun t => ?_,?_⟩
  · by_cases h : t ∈ D ∩ Ioi s
    · simp only [block,ite_eq_left h]
      exact (Physical.state_slice (sub_pos.mpr h.2) μ).1.int
    · simp [block,h]
  · simp_rw [norm_eq_abs,abs_of_nonneg (block_nn _ _ _ _),block_mass]
    exact (integrable_const _).indicator (hD.inter measurableSet_Ioi)

lemma block_cont (T s) (hD : MeasurableSet D) {Y : ℕ → State}
    (hy : Tendsto Y atTop (𝓝 μ)) :
    Tendsto (fun n => delta (strip T) (block s D (Y n)) (block s D μ)) atTop (𝓝 0) := by
  refine scheffe (fun n => block_int T s hD _) (block_int _ _ hD _)
    (fun _ => block_nn _ _ _) (block_nn _ _ _) (fun z => ?_) ?_
  · by_cases h : z.1 ∈ D ∩ Ioi s
    · simp only [block,ite_eq_left h]
      exact ((M_cont (sub_pos.mpr h.2) _).tendsto _).comp hy
    · simp [block,h]
  · simp_rw [integral_prod _ (block_int T s hD _),block_mass,
      integral_indicator_const _ (hD.inter measurableSet_Ioi),smul_eq_mul]
    exact ((mass_cont.tendsto _).comp hy).const_mul _

end StableHeat.Joint
