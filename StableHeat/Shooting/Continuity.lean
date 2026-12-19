import StableHeat.Shooting.Odd

/-!
# Dependence on the stability exponent

The shooting conditions are closed under locally uniform changes of the
clipped differential system. Uniqueness of the profile determines the only
possible limit of initial values. An integrable tail bound is not needed
to pass to the eigenvalues, only a uniform bound vanishing at infinity.
-/
noncomputable section
namespace StableHeat.Shooting
open Set Filter Topology Real

variable {a b C : ℝ}

def canonical (a : ℝ) (ha : a ∈ Ioo (1:ℝ) 2) : Profile a := (profile_exists ha).choose
lemma canonical_even (ha : a ∈ Ioo (1:ℝ) 2) : Function.Even (canonical a ha).F :=
  (profile_exists ha).choose_spec

def initialW (a : ℝ) : ℝ := if h : a ∈ Ioo (1:ℝ) 2 then (canonical a h).w 0 else 0
def potential (a : ℝ) : ℝ → ℝ := if h : a ∈ Ioo (1:ℝ) 2 then (canonical a h).W else 0
def level (a : ℝ) : ℝ :=
  if h : a ∈ Ioo (1:ℝ) 2 then (ground_for_profile (canonical a h)).choose else 0

lemma potential_eq (ha : a ∈ Ioo (1:ℝ) 2) : potential a = (canonical a ha).W :=
  dite_eq_left ha

def eigen (ha : a ∈ Ioo (1:ℝ) 2) : Ground (canonical a ha).W (level a) := by
  rw [level, dite_eq_left ha]
  exact Classical.choice (ground_for_profile (canonical a ha)).choose_spec.2

def mode (ha : a ∈ Ioo (1:ℝ) 2) : Mode (potential a) (level a) := by
  rw [potential_eq ha]
  exact (eigen ha).toMode

theorem potential_strict (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Ioo (1:ℝ) 2)
    (hab : a < b) (x : ℝ) : potential b x < potential a x := by
  rw [potential_eq ha,potential_eq hb]
  exact (canonical a ha).potential_strict _ hab x

theorem level_strict : StrictAntiOn level (Ioo (1:ℝ) 2) := fun _ ha _ hb h =>
  (mode ha).lt (mode hb) (fun x _ => potential_strict ha hb h x)

lemma identify (ha : a ∈ Ioo (1:ℝ) 2) (hc : p a ≤ C) {hC : 0 ≤ C} {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) (p a)) (h : Bounds ((nonlinear C hC).U (a-1) (γ a) v) 0 (p a)) :
    v = initialW a ∧ ∀ x ≥ 0, (nonlinear C hC).W (a-1) (γ a) v x = (canonical a ha).w x := by
  obtain ⟨B,hw,_⟩ := Nonlinear.branch_of_bounds ha hc hv h
  have h' (x) (hx : 0 ≤ x) : (nonlinear C hC).W (a-1) (γ a) v x = (canonical a ha).w x := by
    rw [← hw,← B.asProfile.unique_w (canonical a ha) hx, B.asProfile_w, abs_of_nonneg hx]
  exact ⟨by simpa [initialW,ha] using h' 0 le_rfl, h'⟩

lemma represented (ha : a ∈ Ioo (1:ℝ) 2) (hc : p a ≤ C) (hC : 0 ≤ C) :
    initialW a ∈ Icc (0:ℝ) (p a) ∧
    Bounds ((nonlinear C hC).U (a-1) (γ a) (initialW a)) 0 (p a) ∧
    ∀ x ≥ 0, (nonlinear C hC).W (a-1) (γ a) (initialW a) x = (canonical a ha).w x := by
  obtain ⟨v,hv,h⟩ := Nonlinear.chosen ha hc hC
  obtain ⟨rfl',hw⟩ := identify ha hc hv h
  rw [← rfl']
  exact ⟨hv,h,hw⟩

lemma p_cont (ha : a ∈ Ioo (1:ℝ) 2) : ContinuousAt p a :=
  continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_pos.mpr ha.1).ne'

lemma near (ha : a ∈ Ioo (1:ℝ) 2) (hc : p a < C) :
    ∀ᶠ b in 𝓝 a, b ∈ Ioo (1:ℝ) 2 ∧ p b ≤ C :=
  (show ∀ᶠ b in 𝓝 a, b ∈ Ioo (1:ℝ) 2 from isOpen_Ioo.mem_nhds ha).and
    ((p_cont ha).eventually (gt_mem_nhds hc) |>.mono fun _ h => le_of_lt h)

lemma seed_limit {ι : Type*} {l : Filter ι} {e w : ι → ℝ} {v : ℝ}
    (ha : a ∈ Ioo (1:ℝ) 2) (he : Tendsto e l (𝓝 a)) (hw : Tendsto w l (𝓝 v)) :
    Tendsto (fun i => seed (e i) (w i)) l (𝓝 (seed a v)) := by
  have hg : Tendsto (fun i => γ (e i)) l (𝓝 (γ a)) :=
    ((p_cont ha).tendsto.comp he).sub tendsto_const_nhds
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j <;> simp [seed,Problem.initial] <;>
    first | exact hg | exact he.sub tendsto_const_nhds | exact hw | exact tendsto_const_nhds

theorem initialW_cont (ha : a ∈ Ioo (1:ℝ) 2) : ContinuousAt initialW a := by
  let C := p a + 1
  have hc : p a < C := lt_add_one _
  have hC : 0 ≤ C := by linarith [one_lt_p ha]
  let P := nonlinear C hC
  have hne := near ha hc
  apply (isCompact_Icc (a := (0:ℝ)) (b := C)).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [hne] with b h
    exact Icc_subset_Icc_right h.2 (represented h.1 h.2 hC).1
  intro v hv hv'
  obtain ⟨e,hw,he⟩ := hv'.exists_seq_tendsto
  have hp : Tendsto (fun n => p (e n)) atTop (𝓝 (p a)) := (p_cont ha).tendsto.comp he
  have hs := seed_limit ha he hw
  have ht (x) (hx : 0 ≤ x) :
      Tendsto (fun n => P.U (e n-1) (γ (e n)) (initialW (e n)) x) atTop
        (𝓝 (P.U (a-1) (γ a) v x)) := (P.continuous_at_time hx 3).continuousAt.tendsto.comp hs
  refine (identify ha hc.le (hC := hC) (v := v) ⟨hv.1,?_⟩ ⟨?_,?_,?_⟩).1
  · apply le_of_tendsto_of_tendsto hw hp
    filter_upwards [he.eventually hne] with n hn
    exact (represented hn.1 hn.2 hC).1.2
  · intro x hx
    apply ge_of_tendsto (ht x hx)
    filter_upwards [he.eventually hne] with n hn
    exact (represented hn.1 hn.2 hC).2.1.nonneg x hx
  · intro x hx
    apply le_of_tendsto (ht x hx)
    filter_upwards [he.eventually hne] with n hn
    exact (represented hn.1 hn.2 hC).2.1.upper x hx
  · intro c hc₁ hc₂ x hx hcx
    apply le_of_tendsto (ht x hx)
    have hm : Tendsto (fun n => 2*p (e n)+c) atTop (𝓝 (2*p a+c)) :=
      (tendsto_const_nhds.mul hp).add tendsto_const_nhds
    filter_upwards [he.eventually hne,hm.eventually (gt_mem_nhds hcx)] with n hn hnm
    exact (represented hn.1 hn.2 hC).2.1.slope c hc₁ hc₂ x hx hnm


lemma potential_parameter (ha : a ∈ Ioo (1:ℝ) 2) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousAt (fun b => potential b x) a := by
  let C := p a + 1
  have hc : p a < C := lt_add_one _
  have hC : 0 ≤ C := by linarith [one_lt_p ha]
  let P := nonlinear C hC
  have h (b) (hb : b ∈ Ioo (1:ℝ) 2) (hbc : p b ≤ C) :
      b * P.W (b-1) (γ b) (initialW b) x = potential b x := by
    rw [potential_eq hb, Profile.W, (represented hb hbc hC).2.2 x hx]
  have hs := seed_limit ha tendsto_id (initialW_cont ha).tendsto
  have ht := tendsto_id.mul ((P.continuous_at_time hx 2).continuousAt.tendsto.comp hs)
  change Tendsto (fun b => potential b x) (𝓝 a) (𝓝 (potential a x))
  rw [← h a ha hc.le]
  apply ht.congr'
  filter_upwards [near ha hc] with b hb
  exact h b hb.1 hb.2

lemma potential_cont (ha : a ∈ Ioo (1:ℝ) 2) : Continuous (potential a) := by
  rw [potential_eq ha]
  exact (canonical a ha).continuous_W

lemma potential_joint (ha : a ∈ Ioo (1:ℝ) 2) {x : ℝ} (hx : 0 ≤ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (a,x), |potential z.1 z.2 - potential a z.2| < ε := by
  have hn : ∀ᶠ b in 𝓝 a, b ∈ Ioo (1:ℝ) 2 ∧ |potential b x - potential a x| < ε := by
    refine (show ∀ᶠ b in 𝓝 a, b ∈ Ioo (1:ℝ) 2 from isOpen_Ioo.mem_nhds ha).and ?_
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp
      (potential_parameter ha hx).tendsto ε hε
  obtain ⟨l,⟨hl,hle⟩,hla⟩ := ((hn.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ b in 𝓝[<] a, b < a from self_mem_nhdsWithin)).exists
  obtain ⟨r,⟨hr,hre⟩,har⟩ := ((hn.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ b in 𝓝[>] a, a < b from self_mem_nhdsWithin)).exists
  have h₁ : ∀ᶠ y in 𝓝 x, potential l y - potential a y < ε :=
    ((potential_cont hl).sub (potential_cont ha)).continuousAt.eventually
      (gt_mem_nhds (abs_lt.mp hle).2)
  have h₂ : ∀ᶠ y in 𝓝 x, -ε < potential r y - potential a y :=
    ((potential_cont hr).sub (potential_cont ha)).continuousAt.eventually
      (lt_mem_nhds (abs_lt.mp hre).1)
  have h₃ : ∀ᶠ b in 𝓝 a, b ∈ Ioo l r := isOpen_Ioo.mem_nhds ⟨hla,har⟩
  filter_upwards [continuousAt_fst.eventually h₃, continuousAt_snd.eventually h₁,
    continuousAt_snd.eventually h₂] with z hz h₁' h₂'
  have hb : z.1 ∈ Ioo (1:ℝ) 2 := ⟨hl.1.trans hz.1, hz.2.trans hr.2⟩
  exact abs_lt.mpr ⟨h₂'.trans (sub_lt_sub_right (potential_strict hb hr hz.2 z.2) _),
    (sub_lt_sub_right (potential_strict hl hb hz.1 z.2) _).trans h₁'⟩

lemma potential_tail (ha : a ∈ Ioo (1:ℝ) 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ x ≥ T, potential a x < ε := by
  let P := canonical a ha
  obtain ⟨A,hA⟩ := P.log_upper (d := 1/3) (by norm_num) (by norm_num)
  have h : 0 < a-1 := sub_pos.mpr ha.1
  let R := 3*(log a + (a-1)*A - log ε)/(a-1)
  refine ⟨√R+1, fun x hx => ?_⟩
  have hx' : R < x^2 := (show R ≤ (√R)^2 from by
    rcases le_total R 0 with hR|hR
    · exact hR.trans (sq_nonneg _)
    · exact (sq_sqrt hR).symm.le).trans_lt (by nlinarith [sqrt_nonneg R])
  unfold R at hx'
  rw [div_lt_iff₀ h] at hx'
  rw [potential_eq ha,← log_lt_log_iff (P.W_pos x) hε,P.logW_eq]
  linarith [mul_le_mul_of_nonneg_left (hA x) h.le]

theorem potential_uniform (ha : a ∈ Ioo (1:ℝ) 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 a, ∀ x ≥ 0, |potential b x - potential a x| < ε := by
  obtain ⟨l,hl,hla⟩ := exists_between ha.1
  have hl' : l ∈ Ioo (1:ℝ) 2 := ⟨hl,hla.trans ha.2⟩
  obtain ⟨T,hT⟩ := potential_tail hl' hε
  have hfin : ∀ᶠ b in 𝓝 a, ∀ x ∈ Icc (0:ℝ) T, |potential b x - potential a x| < ε :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun _ hx =>
      potential_joint ha hx.1 hε
  filter_upwards [hfin,lt_mem_nhds hla,isOpen_Ioo.mem_nhds ha] with b hb hlb hb' x hx
  rcases le_total x T with h|h
  · exact hb x ⟨hx,h⟩
  have hlb' := (potential_strict hl' hb' hlb x).trans (hT _ h)
  have hla' := (potential_strict hl' ha hla x).trans (hT _ h)
  have pos (c) (hc : c ∈ Ioo (1:ℝ) 2) : 0 < potential c x := by
    rw [potential_eq hc]
    exact (canonical c hc).W_pos _
  exact abs_lt.mpr ⟨by linarith [pos b hb'], by linarith [pos a ha]⟩

theorem level_continuous : ContinuousOn level (Ioo (1:ℝ) 2) := by
  intro a ha
  apply ContinuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [potential_uniform ha hε,isOpen_Ioo.mem_nhds ha] with b hb hb'
  rw [Real.dist_eq]
  exact (mode hb').stability (mode ha) hb

end StableHeat.Shooting
