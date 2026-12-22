import checks.GridPath
import checks.CountableJumpsLemma
import StableHeat.Picard.Cadlag

/-!
# Proposition 3.1, Step 3, lines 1816–1823

Deterministic common-clock convergence for finite families of fields and
tests. The orientation here compares the nth path at t with the limiting
path at τₙ(t). For J₁ these clocks are increasing homeomorphisms tending
uniformly to the identity. The arguments need only the properties stated
below. No probability-law convergence is asserted.
-/

noncomputable section
namespace Manuscript.Mesh
open Set MeasureTheory Filter Topology StableHeat Joint

variable {a T : ℝ} {l : ℕ} {τ : ℕ → ℝ → ℝ}
  {X : ℕ → ℝ → ℝ} {x : ℝ → ℝ}

/-- Uniform error after applying a specified clock to the limiting path. -/
def AlongClock (T : ℝ) (τ : ℕ → ℝ → ℝ) (X : ℕ → ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, |X n t - x (τ n t)| < ε

private lemma interval_bound (hc : IsCadlag (fun t => x (max t 0))) (T : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, |x t| ≤ C := by
  obtain ⟨C,hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hc
    (isCompact_Icc (a := (0:ℝ)) (b := T))).exists_norm_le
  refine ⟨C,fun t ht => ?_⟩
  rw [← Real.norm_eq_abs]
  exact hC _ ⟨t,ht,congrArg x (max_eq_left ht.1)⟩

private lemma AlongClock.weight {B : ℕ → ℝ} {b : ℝ}
    (h : AlongClock T τ X x) (hm : ∀ n, MapsTo (τ n) (Icc 0 T) (Icc 0 T))
    (hc : IsCadlag (fun t => x (max t 0))) (hb : Tendsto B atTop (𝓝 b)) :
    AlongClock T τ (fun n t => B n * X n t) (fun t => b * x t) := by
  obtain ⟨C,hC⟩ := interval_bound hc T
  intro ε hε
  have he : Tendsto (fun n => |B n - b| * C) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,zero_mul] using (hb.sub_const b).abs.mul_const C
  have hk : 0 < |b|+1 := by positivity
  filter_upwards [hb.abs.eventually (gt_mem_nhds (lt_add_of_pos_right |b| zero_lt_one)),
    h (ε/2/(|b|+1)) (div_pos (half_pos hε) hk),
    he.eventually (gt_mem_nhds (half_pos hε))] with n hn hu hv t ht
  have h₁ : |B n| * |X n t - x (τ n t)| ≤ ε/2 :=
    (mul_le_mul hn.le (hu t ht).le (abs_nonneg _) hk.le).trans_eq (mul_div_cancel₀ _ hk.ne')
  have h₂ := (mul_le_mul_of_nonneg_left (hC _ (hm n ht)) (abs_nonneg (B n - b))).trans_lt hv
  rw [show B n * X n t - b * x (τ n t) =
    B n * (X n t - x (τ n t)) + (B n - b) * x (τ n t) by ring]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_mul]
  linarith only [h₁,h₂]

private lemma clock_sum {ι : Type*} (s : Finset ι)
    {F : ι → ℕ → ℝ → ℝ} {f : ι → ℝ → ℝ} (h : ∀ i, AlongClock T τ (F i) (f i)) :
    AlongClock T τ (fun n t => ∑ i ∈ s, F i n t) (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    exact .of_forall fun _ _ _ => by simpa using hε
  | @insert i s hi ih =>
    intro ε hε
    filter_upwards [h i _ (half_pos hε),ih _ (half_pos hε)] with n hn hs t ht
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_sub_add_comm]
    exact (abs_add_le _ _).trans_lt ((add_lt_add (hn t ht) (hs t ht)).trans_eq (add_halves ε))

/-- The actual finite linear combination of the càdlàg cell paths. -/
def gridSum (a T : ℝ) (l : ℕ) (u : Lone T) (c : ↥(cells T l) → ℝ → ℝ) (t : ℝ) :=
  ∑ j : ↥(cells T l), multiplier a l j.val u * c j t

theorem gridSum_cadlag (a : ℝ) (u : Lone T) {c : ↥(cells T l) → ℝ → ℝ}
    (hc : ∀ j, IsCadlag (fun t => c j (max t 0))) :
    IsCadlag (fun t => gridSum a T l u c (max t 0)) :=
  Cut.cad_sum (I := Finset.univ)
    (F := fun (j : ↥(cells T l)) t => multiplier a l j.val u * c j (max t 0))
    (fun j _ => (hc j).continuous_comp
      (show Continuous (fun z : ℝ => multiplier a l j.val u * z) by fun_prop))

/-- Agreement with the L¹-valued assembly used in `Mesh.grid_identity`. -/
theorem gridSum_pack (a : ℝ) (u : Lone T) {c : ↥(cells T l) → ℝ → ℝ}
    (hc : ∀ j, IsCadlag (fun t => c j (max t 0))) :
    timePack T (gridSum a T l u c) = assembled a T l (u, fun j => timePack T (c j)) := by
  apply Lp.ext
  refine (timePack_coe (cadlag_mem (u := gridSum a T l u c) (gridSum_cadlag a u hc) T)).trans ?_
  refine EventuallyEq.trans ?_ (assembled_coe a T l (u, fun j => timePack T (c j))).symm
  filter_upwards [ae_all_iff.mpr (fun j => timePack_coe (cadlag_mem (u := c j) (hc j) T))]
    with t ht
  exact Finset.sum_congr rfl fun j _ => congrArg (fun z => multiplier a l j.val u * z) (ht j).symm

variable {ι κ : Type*} {U : ℕ → ι → Lone T} {u : ι → Lone T}
  {C : ℕ → κ → ↥(cells T l) → ℝ → ℝ} {c : κ → ↥(cells T l) → ℝ → ℝ}

/-- One index threshold works simultaneously for every field, test and
time. Neither the coefficients nor the sums require a new time change. -/
theorem grid_common_clock [Finite ι] [Finite κ] (ha : 0 < a)
    (hm : ∀ n, MapsTo (τ n) (Icc 0 T) (Icc 0 T))
    (hu : ∀ i, Tendsto (fun n => U n i) atTop (𝓝 (u i)))
    (hc : ∀ r j, IsCadlag (fun t => c r j (max t 0)))
    (h : ∀ r j, AlongClock T τ (fun n => C n r j) (c r j)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i r, ∀ t ∈ Icc 0 T,
      |gridSum a T l (U n i) (C n r) t - gridSum a T l (u i) (c r) (τ n t)| < ε := by
  intro ε hε
  refine eventually_all.mpr fun i => eventually_all.mpr fun r => ?_
  exact clock_sum (T := T) (τ := τ) (Finset.univ : Finset ↥(cells T l))
    (F := fun j n t => multiplier a l j.val (U n i) * C n r j t)
    (f := fun j t => multiplier a l j.val (u i) * c r j t)
    (fun j => (h r j).weight hm (hc r j) ((multiplier_cont ha T l j.val).tendsto _
      |>.comp (hu i))) ε hε

/-- The deterministic implication from J₁ convergence to L¹ convergence.
The proof only uses pointwise convergence of the clocks to the identity
and the uniform path error. -/
theorem AlongClock.time_L1 (h : AlongClock T τ X x)
    (hm : ∀ n, MapsTo (τ n) (Icc 0 T) (Icc 0 T))
    (ht : ∀ t ∈ Icc 0 T, Tendsto (fun n => τ n t) atTop (𝓝 t))
    (hX : ∀ n, IsCadlag (fun t => X n (max t 0)))
    (hx : IsCadlag (fun t => x (max t 0))) :
    Tendsto (fun n => timePack T (X n)) atTop (𝓝 (timePack T x)) := by
  have hi n := cadlag_mem (u := X n) (hX n) T
  have hj := cadlag_mem (u := x) hx T
  have hd (n : ℕ) : dist (timePack T (X n)) (timePack T x) =
      ∫ t, |X n t - x t| ∂spanTime T := by
    rw [time_distance]
    apply integral_congr_ae
    filter_upwards [timePack_coe (hi n),timePack_coe hj] with t hn hh
    rw [hn,hh]
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [hd]
  obtain ⟨B,hB⟩ := interval_bound hx T
  have hc : ∀ᵐ t ∂volume, ContinuousAt (fun t => x (max t 0)) t :=
    ae_iff.mpr ((Details.countable_right_jumps hx.isRightContinuous).measure_zero volume)
  have hz : (∫ _ : ℝ, (0 : ℝ) ∂spanTime T) = 0 := integral_zero _ _
  rw [← hz]
  refine tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun _ => 1 + (B+B)) (.of_forall fun n => ((hi n).sub hj).abs.aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [h 1 zero_lt_one] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    have ht₀ : t ∈ Icc 0 T := ⟨ht'.1.le,ht'.2⟩
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub_le _ (x (τ n t)) _).trans (add_le_add (hn t ht₀).le
      ((abs_sub _ _).trans (add_le_add (hB _ (hm n ht₀)) (hB t ht₀))))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hc] with t ht' hc'
    have ht₀ : t ∈ Icc 0 T := ⟨ht'.1.le,ht'.2⟩
    have hct : ContinuousAt x t := by
      refine hc'.congr ?_
      filter_upwards [le_mem_nhds ht'.1] with s hs
      rw [max_eq_left hs]
    have hp : Tendsto (fun n => X n t) atTop (𝓝 (x t)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [h _ (half_pos hε),Metric.tendsto_nhds.mp
        (hct.tendsto.comp (ht t ht₀)) _ (half_pos hε)] with n hn hs
      rw [Real.dist_eq] at hs ⊢
      exact (abs_sub_le _ (x (τ n t)) _).trans_lt
        ((add_lt_add (hn t ht₀) hs).trans_eq (add_halves ε))
    simpa only [sub_self,abs_zero] using (hp.sub_const (x t)).abs

/-- Application to the original `assembled` L¹ vectors, component by
component, for clocks converging uniformly to the identity. -/
theorem grid_common_clock_L1 [Finite ι] [Finite κ] (ha : 0 < a)
    (hm : ∀ n, MapsTo (τ n) (Icc 0 T) (Icc 0 T))
    (ht : TendstoUniformlyOn τ id atTop (Icc 0 T))
    (hu : ∀ i, Tendsto (fun n => U n i) atTop (𝓝 (u i)))
    (hC : ∀ n r j, IsCadlag (fun t => C n r j (max t 0)))
    (hc : ∀ r j, IsCadlag (fun t => c r j (max t 0)))
    (h : ∀ r j, AlongClock T τ (fun n => C n r j) (c r j)) (i : ι) (r : κ) :
    Tendsto (fun n => assembled a T l (U n i, fun j => timePack T (C n r j))) atTop
      (𝓝 (assembled a T l (u i, fun j => timePack T (c r j)))) := by
  have he : AlongClock T τ (fun n => gridSum a T l (U n i) (C n r)) (gridSum a T l (u i) (c r)) :=
    fun ε hε => (grid_common_clock ha hm hu hc h ε hε).mono fun _ hn => hn i r
  have hp := he.time_L1 hm (fun t ht' => ht.tendsto_at ht')
    (fun n => gridSum_cadlag a (U n i) (hC n r)) (gridSum_cadlag a (u i) (hc r))
  rw [gridSum_pack a (u i) (hc r)] at hp
  exact hp.congr' (.of_forall fun n => gridSum_pack a (U n i) (hC n r))

end Manuscript.Mesh

#print axioms Manuscript.Mesh.gridSum_cadlag
#print axioms Manuscript.Mesh.gridSum_pack
#print axioms Manuscript.Mesh.grid_common_clock
#print axioms Manuscript.Mesh.AlongClock.time_L1
#print axioms Manuscript.Mesh.grid_common_clock_L1
