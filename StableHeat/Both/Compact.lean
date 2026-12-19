import StableHeat.Both.Separation

/-! Uniform separation on the two compact simplices, followed by
undoing the normalization of the affine factors. -/
noncomputable section
namespace StableHeat.Both
open Real Set Filter Topology MeasureTheory SPDE.Dynkin
variable {a η t s u v c : ℝ}

abbrev Params := (ℝ × ℝ) × (ℝ × ℝ × ℝ)
def region (η : ℝ) := Icc (0:Params) 1 ∩
  ({p : Params | p.1.1+p.1.2 = 1} ∩
  {p : Params | p.2.1+p.2.2.1+p.2.2.2 = 1} ∩ {p : Params | η ≤ |p.1.1-p.1.2|})

def contrast (a t s c u v r : ℝ) :=
  (wave (root a t) c u r - wave (root a s) c v r)^2
def action (a : ℝ) (p : Params) :=
  ∫ r in (1:ℝ)..2, contrast a p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 r

lemma compact (η) : IsCompact (region η) :=
  isCompact_Icc.inter_right (((isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)).inter
    (isClosed_le continuous_const (by fun_prop)))

lemma action_cont (ha : 0 < a) : Continuous (action a) := by
  let f (p : Params) (r : ℝ) := contrast a p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 r
  have he : Continuous (Function.uncurry f) := by
    have hh := (show 0 ≤ 1/a by positivity)
    unfold Function.uncurry f contrast wave root
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' he _ _

lemma action_pos (ha : 0 < a) (he : 0 < η) {p : Params} (hp : p ∈ region η) :
    0 < action a p := by
  have hn := hp.1.1
  apply separate hn.2.1 hn.2.2.1 hn.2.2.2 hp.2.1.2
  intro h
  have ht := congrArg (·^a) h
  rw [root_pow ha hn.1.1,root_pow ha hn.1.2] at ht
  exact (abs_pos.mp (he.trans_le hp.2.2)) (sub_eq_zero.mpr ht)

lemma region_mem (ht : 0 ≤ t) (hs : 0 ≤ s) (he : t+s=1) (hd : η ≤ |t-s|)
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) (hf : c+u+v=1) :
    ((t,s),(c,u,v)) ∈ region η :=
  ⟨⟨⟨⟨ht,hs⟩,hc,hu,hv⟩,⟨⟨show t ≤ 1 by linarith,show s ≤ 1 by linarith⟩,
    show c ≤ 1 by linarith,show u ≤ 1 by linarith,show v ≤ 1 by linarith⟩⟩,⟨he,hf⟩,hd⟩

lemma normalized (ha : 0 < a) (he : 0 < η) (hl : η ≤ 1) :
    ∃ C > 0, ∀ p ∈ region η, C ≤ action a p := by
  have hm : ((1,0),(1,0,0)) ∈ region η :=
    region_mem zero_le_one le_rfl (by norm_num) (by simpa using hl)
      zero_le_one le_rfl le_rfl (by norm_num)
  obtain ⟨p,hp,h⟩ := (compact η).exists_isMinOn ⟨_,hm⟩ (action_cont ha).continuousOn
  exact ⟨_,action_pos ha he hp,fun _ hq => h hq⟩

lemma normalize_wave (x u r : ℝ) (hc : 0 < c) :
    wave x 1 u r = √c * wave x (1/c) (u/c) r := by
  rw [wave,wave,mul_left_comm (√c),← sqrt_mul hc.le]
  congr 2
  field_simp

lemma unscale (a t s u v : ℝ) (hc : 0 < c) :
    (∫ r in (1:ℝ)..2, contrast a t s 1 u v r) =
    c * action a ((t,s),(1/c,u/c,v/c)) := by
  rw [action,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [contrast]
  rw [normalize_wave _ u r hc,normalize_wave _ v r hc,← mul_sub,mul_pow,sq_sqrt hc.le]

theorem uniform (ha : 0 < a) (he : 0 < η) (hl : η ≤ 1) :
    ∃ C > 0, ∀ t s, 0 ≤ t → 0 ≤ s → t+s=1 → η ≤ |t-s| →
      ∀ u ≥ 0, ∀ v ≥ 0, C ≤ ∫ r in (1:ℝ)..2, contrast a t s 1 u v r := by
  obtain ⟨C,hC,h⟩ := normalized ha he hl
  refine ⟨C,hC,fun t s ht hs hts hd u hu v hv => ?_⟩
  let w := 1+u+v
  have hw : 0 < w := by unfold w; positivity
  have hm : ((t,s),(1/w,u/w,v/w)) ∈ region η :=
    region_mem ht hs hts hd (by positivity) (by positivity) (by positivity)
      (by rw [← add_div,← add_div]; exact div_self hw.ne')
  rw [unscale _ _ _ _ _ hw]
  exact (le_mul_of_one_le_left hC.le (show 1 ≤ w by unfold w; linarith)).trans
    (mul_le_mul_of_nonneg_left (h _ hm) hw.le)

end StableHeat.Both
