import EndpointUnique1222
import StableHeat.Form.Rayleigh

/-!
# Passage to the quadratic profile in Proposition 2.14

The interior potential and level have a dummy value outside (1,2).
The endpoint is constructed from the ODE and its Gaussian bounds.
We pass to the limit in the clipped flow, remove clipping, and compare
the resulting variational ground state with the interior ones.
-/

noncomputable section
namespace StableHeat.Endpoint1222
open Shooting Set Filter Real Topology

private lemma near_two :
    ∀ᶠ a : ℝ in 𝓝[<] (2:ℝ), a ∈ Ioo (1:ℝ) 2 ∧ p a ≤ 2 := by
  filter_upwards [Ioo_mem_nhdsLT (show (3:ℝ)/2 < 2 by norm_num)] with a ha
  have h : 1 < a := by linarith [ha.1]
  refine ⟨⟨h,ha.2⟩,?_⟩
  rw [p,div_le_iff₀ (sub_pos.mpr h)]
  linarith [ha.1]

private lemma par_limit :
    Tendsto (fun a : ℝ => a) (𝓝[<] (2:ℝ)) (𝓝 2) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private lemma p_limit : Tendsto p (𝓝[<] (2:ℝ)) (𝓝 1) := by
  have h : Tendsto p (𝓝[<] (2:ℝ)) (𝓝 (1 / ((2:ℝ)-1))) :=
    tendsto_const_nhds.div (par_limit.sub_const 1) (by norm_num)
  norm_num at h
  exact h

private lemma seed_exists :
    ∃ v ∈ Icc (0:ℝ) 1, Tendsto initialW (𝓝[<] (2:ℝ)) (𝓝 v) := by
  let S := initialW '' Ioo (1:ℝ) 2
  have hn : S.Nonempty := ⟨_,3/2,⟨by norm_num,by norm_num⟩,rfl⟩
  have lo : (0:ℝ) ∈ lowerBounds S := by
    rintro _ ⟨a,ha,rfl⟩
    rw [initialW,dite_eq_left ha]
    exact ((canonical a ha).w_pos 0).le
  have h : Tendsto initialW (𝓝[<] (2:ℝ)) (𝓝 (sInf S)) := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro b hb
      filter_upwards [near_two] with a ha
      exact hb.trans_le (csInf_le ⟨0,lo⟩ ⟨a,ha.1,rfl⟩)
    · intro b hb
      obtain ⟨_,⟨a,ha,rfl⟩,hba⟩ := exists_lt_of_csInf_lt hn hb
      filter_upwards [Ioo_mem_nhdsLT ha.2] with x hx
      have hx' : x ∈ Ioo (1:ℝ) 2 := ⟨ha.1.trans hx.1,hx.2⟩
      refine lt_trans ?_ hba
      rw [initialW,initialW,dite_eq_left hx',dite_eq_left ha]
      have ht := potential_strict ha hx' hx.1 0
      rw [potential_eq ha,potential_eq hx',Profile.W,Profile.W] at ht
      exact lt_of_mul_lt_mul_left
        ((mul_lt_mul_of_pos_right hx.1 ((canonical x hx').w_pos 0)).trans ht)
        (zero_lt_one.trans ha.1).le
  refine ⟨sInf S,⟨le_csInf hn lo,le_of_tendsto_of_tendsto h p_limit ?_⟩,h⟩
  filter_upwards [near_two] with a ha
  exact (represented ha.1 ha.2 (by norm_num)).1.2

private lemma profile_limit :
    ∃ Q : Quadratic, ∀ x ≥ 0, Tendsto (fun a => potential a x)
      (𝓝[<] (2:ℝ)) (𝓝 (2 * Q.F x)) := by
  let P := nonlinear 2 (by norm_num)
  obtain ⟨v,hv,hw⟩ := seed_exists
  have hg : Tendsto γ (𝓝[<] (2:ℝ)) (𝓝 (1/2)) := by
    have h : Tendsto γ (𝓝[<] (2:ℝ)) (𝓝 (1-1/2)) := p_limit.sub_const (1/2)
    rwa [show (1:ℝ)-1/2 = 1/2 by norm_num] at h
  have hb : Tendsto (fun a : ℝ => a-1) (𝓝[<] (2:ℝ)) (𝓝 1) := by
    simpa only [show (2:ℝ) - 1 = 1 by norm_num] using par_limit.sub_const 1
  have hs : Tendsto (fun a => seed a (initialW a)) (𝓝[<] (2:ℝ))
      (𝓝 (Problem.initial 1 (1/2) v)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases j <;> simp [seed,Problem.initial] <;>
      first | simpa only [one_div] using hg | exact hb | exact hw
  have ht (x) (hx : 0 ≤ x) :
      Tendsto (fun a => P.U (a-1) (γ a) (initialW a) x) (𝓝[<] (2:ℝ))
        (𝓝 (P.U 1 (1/2) v x)) := (P.continuous_at_time hx 3).continuousAt.tendsto.comp hs
  have hu : Bounds (P.U 1 (1/2) v) 0 1 := by
    constructor
    · intro x hx
      apply ge_of_tendsto (ht x hx)
      filter_upwards [near_two] with a ha
      exact (represented ha.1 ha.2 (by norm_num)).2.1.nonneg x hx
    · intro x hx
      apply le_of_tendsto (ht x hx)
      filter_upwards [near_two] with a ha
      exact (represented ha.1 ha.2 (by norm_num)).2.1.upper x hx
    · intro c hc hc' x hx hcx
      apply le_of_tendsto (ht x hx)
      have hm : Tendsto (fun a => 2*p a+c) (𝓝[<] (2:ℝ)) (𝓝 (2*1+c)) :=
        (tendsto_const_nhds.mul p_limit).add tendsto_const_nhds
      filter_upwards [near_two,hm.eventually (gt_mem_nhds hcx)] with a ha hax
      exact (represented ha.1 ha.2 (by norm_num)).2.1.slope c hc hc' x hx hax
  obtain ⟨Q,hQ⟩ := of_seed hv hu
  refine ⟨Q,fun x hx => ?_⟩
  rw [hQ x hx]
  have hd : Tendsto (fun a => P.W (a-1) (γ a) (initialW a) x)
      (𝓝[<] (2:ℝ)) (𝓝 (P.W 1 (1/2) v x)) :=
    (P.continuous_at_time hx 2).continuousAt.tendsto.comp hs
  apply (par_limit.mul hd).congr'
  filter_upwards [near_two] with a ha
  rw [potential_eq ha.1,Profile.W]
  exact congrArg (fun z => a*z) ((represented ha.1 ha.2 (by norm_num)).2.2 x hx)

def quadratic : Quadratic := profile_limit.choose
def V₂ (x : ℝ) : ℝ := 2 * quadratic.F x
def Λ₂ : ℝ := Form.rayleigh V₂

theorem quadratic_unique (Q : Quadratic) : Q.F = quadratic.F := Q.unique_F quadratic

lemma point_limit (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun a => potential a x) (𝓝[<] (2:ℝ)) (𝓝 (V₂ x)) :=
  profile_limit.choose_spec x hx

lemma V₂_cont : Continuous V₂ := continuous_const.mul quadratic.continuous_F
lemma V₂_pos (x : ℝ) : 0 < V₂ x := mul_pos (by norm_num) (quadratic.pos x)
lemma V₂_anti : AntitoneOn V₂ (Ici 0) :=
  fun _ hx _ hy h => mul_le_mul_of_nonneg_left (quadratic.falling hx hy h) (by norm_num)
lemma V₂_even : Function.Even V₂ := fun x => by rw [V₂,quadratic.even]; rfl

lemma lower (a : ℝ) (ha : a ∈ Ioo (1:ℝ) 2) (x : ℝ) (hx : 0 ≤ x) :
    V₂ x ≤ potential a x := by
  apply le_of_tendsto (point_limit x hx)
  filter_upwards [Ioo_mem_nhdsLT ha.2] with b hb
  exact (potential_strict ha ⟨ha.1.trans hb.1,hb.2⟩ hb.1 x).le

private lemma joint_upper (x : ℝ) (hx : 0 ≤ x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z : ℝ × ℝ in (𝓝[<] (2:ℝ)) ×ˢ (𝓝 x), potential z.1 z.2 - V₂ z.2 < ε := by
  have he' := (point_limit x hx).eventually (gt_mem_nhds (lt_add_of_pos_right (V₂ x) he))
  obtain ⟨a,ha,hax⟩ := (near_two.and he').exists
  change potential a x < V₂ x + ε at hax
  have hh : ∀ᶠ y in 𝓝 x, potential a y - V₂ y < ε :=
    ((potential_cont ha.1).sub V₂_cont).continuousAt.eventually
      (gt_mem_nhds (show potential a x - V₂ x < ε by linarith))
  filter_upwards [Filter.Eventually.prod_mk (show ∀ᶠ b in 𝓝[<] (2:ℝ), b ∈ Ioo a 2
    from Ioo_mem_nhdsLT ha.1.2) hh] with z hz
  exact (sub_lt_sub_right (potential_strict ha.1 ⟨ha.1.1.trans hz.1.1,hz.1.2⟩
    hz.1.1 z.2) _).trans hz.2

theorem uniform_limit {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in 𝓝[<] (2:ℝ), ∀ x ≥ 0, |potential a x - V₂ x| < ε := by
  have hl : (3:ℝ)/2 ∈ Ioo (1:ℝ) 2 := ⟨by norm_num,by norm_num⟩
  obtain ⟨T,hT⟩ := potential_tail hl he
  have hh : ∀ᶠ z : ℝ × ℝ in (𝓝[<] (2:ℝ)) ×ˢ (𝓝ˢ (Icc (0:ℝ) T)),
      potential z.1 z.2 - V₂ z.2 < ε := by
    rw [isCompact_Icc.prod_nhdsSet_eq_biSup]
    exact eventually_iSup.mpr fun x => eventually_iSup.mpr fun hx => joint_upper x hx.1 he
  have hf : ∀ᶠ a in 𝓝[<] (2:ℝ), ∀ x ∈ Icc (0:ℝ) T, potential a x - V₂ x < ε :=
    hh.curry.mono fun _ h => h.self_of_nhdsSet
  filter_upwards [hf,near_two,Ioo_mem_nhdsLT hl.2] with a hfin ha hla x hx
  rw [abs_of_nonneg (sub_nonneg.mpr (lower _ ha.1 x hx))]
  rcases le_total x T with h|h
  · exact hfin x ⟨hx,h⟩
  exact (sub_lt_self _ (V₂_pos x)).trans ((potential_strict hl ha.1 hla.1 x).trans (hT x h))

theorem ground_two : Nonempty (Ground V₂ Λ₂) := by
  obtain ⟨l,_,⟨G⟩⟩ := ground_exists V₂_cont (fun x _ => (V₂_pos x).le) V₂_anti
  have hB : Form.Bounded V₂ := by
    refine ⟨V₂_cont,fun x => ?_⟩
    rw [abs_of_pos (V₂_pos x)]
    rcases le_total 0 x with h|h
    · exact V₂_anti self_mem_Ici h h
    · rw [← V₂_even x]
      exact V₂_anti self_mem_Ici (neg_nonneg.mpr h) (neg_nonneg.mpr h)
  rw [Λ₂,G.identify hB V₂_even]
  exact ⟨G⟩

theorem level_limit : Tendsto level (𝓝[<] (2:ℝ)) (𝓝 Λ₂) := by
  obtain ⟨G⟩ := ground_two
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [near_two,uniform_limit hε] with a ha hv
  rw [Real.dist_eq]
  exact (mode ha.1).stability G.toMode hv

theorem half_lt : 1/2 < Λ₂ := by
  obtain ⟨G⟩ := ground_two
  exact G.toMode.lt quadratic.baseMode fun x _ => by unfold V₂; linarith [quadratic.pos x]

end StableHeat.Endpoint1222

#print axioms StableHeat.Endpoint1222.quadratic_unique
#print axioms StableHeat.Endpoint1222.uniform_limit
#print axioms StableHeat.Endpoint1222.level_limit
#print axioms StableHeat.Endpoint1222.half_lt
