import checks.Propagation

/-! Pointwise perturbation inequalities. The majorant on the right is
the unperturbed positive propagator applied to the absolute initial data. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form Heat Mix
open scoped ENNReal NNReal
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime}

variable {U : SpaceTime}

lemma split_signed (hf : BB f) :
    ∃ g h, Data g ∧ Data h ∧ (fun x => g x-h x) = f ∧
      (fun x => g x+h x) = (fun x => |f x|) := by
  have ha := abs_data hf
  refine ⟨fun x => (1/2)*(|f x|+f x),fun x => (1/2)*(|f x|-f x),
    ⟨(ha.toBB.add hf).scale _,fun x => ?_⟩,⟨(ha.toBB.sub hf).scale _,fun x => ?_⟩,?_,?_⟩
  · linarith only [neg_le_abs (f x)]
  · linarith only [le_abs_self (f x)]
  · ext; ring
  · ext; ring

lemma signed_compare (H : Regime s T V) (h : Killed s T V u) (k : Killed s T U v)
    (hn : ∀ r ∈ Icc s T, ∀ x, 0 ≤ v r x)
    (he : ∀ y, |u s y| ≤ v s y) (hc : Cost s T V U D) (x) :
    |u T x| ≤ exp D * v T x := by
  rw [abs_le']
  refine ⟨h.compare k H.hs H.ht H.rate hn (fun y => (le_abs_self _).trans (he y)) hc x,?_⟩
  simpa only [neg_one_mul] using (h.scale H.hs (-1)).compare k H.hs H.ht H.rate hn
    (fun y => by simpa using (neg_le_abs _).trans (he y)) hc x

lemma compare_abs_diff (H : Regime s T V) (G : Regime s T U) (hf : Data f)
    (hI : 0 ≤ I) (hv : Cost s T V U I) (hu : Cost s T U V I) :
    ∃ u v, Killed s T V u ∧ Killed s T U v ∧ u s = f ∧ v s = f ∧
      ∀ x, |u T x - v T x| ≤ (exp I - 1) * v T x := by
  obtain ⟨u,h,h₀,hn⟩ := H.solve_nn hf
  obtain ⟨v,k,k₀,kn⟩ := G.solve_nn hf
  refine ⟨u,v,h,k,h₀,k₀,fun x => ?_⟩
  have hi := h.compare k H.hs H.ht H.rate kn (by rw [h₀,k₀]; exact fun _ => le_rfl) hv x
  have hj := k.compare h H.hs H.ht G.rate hn (by rw [h₀,k₀]; exact fun _ => le_rfl) hu x
  rw [abs_le']
  refine ⟨by linarith only [hi],?_⟩
  have hp := sub_nonneg.mpr (one_le_exp_iff.mpr hI)
  rcases le_total (u T x) (v T x) with hh|hh
  · linarith only [hj,mul_le_mul_of_nonneg_left hh hp]
  · exact (neg_nonpos.mpr (sub_nonneg.mpr hh)).trans
      (mul_nonneg hp (kn T (right_mem_Icc.mpr H.ht) x))

theorem signed_difference (H : Regime s T V) (G : Regime s T U)
    (h : Killed s T V u) (k : Killed s T U v) (he : u s = v s)
    (hI : 0 ≤ I) (hv : Cost s T V U I) (hu : Cost s T U V I) :
    ∃ w, Killed s T U w ∧ w s = (fun x => |u s x|) ∧
      ∀ x, |u T x - v T x| ≤ (exp I - 1)*w T x := by
  obtain ⟨g,f,hg,hf,hsub,hadd⟩ := split_signed (h.seg.bb s (left_mem_Icc.mpr H.ht))
  obtain ⟨u₁,v₁,hu₁,hv₁,h₁,k₁,b₁⟩ := compare_abs_diff H G hg hI hv hu
  obtain ⟨u₂,v₂,hu₂,hv₂,h₂,k₂,b₂⟩ := compare_abs_diff H G hf hI hv hu
  have e₁ := H.unique h (hu₁.sub hu₂) (by rw [h₁,h₂,hsub])
  have e₂ := G.unique k (hv₁.sub hv₂) (by rw [k₁,k₂,hsub,he])
  refine ⟨_,hv₁.add hv₂ H.hs,by rw [k₁,k₂,hadd],?_⟩
  intro x
  rw [e₁,e₂,sub_sub_sub_comm,mul_add]
  exact (abs_sub _ _).trans (add_le_add (b₁ x) (b₂ x))

lemma gauged_abs (ht : 0 < t) (he : v t = fun x => |u t x|) :
    gauged a v t = fun z => |gauged a u t z| := by
  ext z
  rw [gauged,gauged,state,he,renorm_abs ht,abs_mul,
    abs_of_pos (rpow_pos_of_pos ht _)]
  rfl

lemma gauged_domination (ht : 0 < t) (h : ∀ x, |u t x| ≤ C*v t x) (a z) :
    |gauged a u t z| ≤ C * gauged a v t z := by
  unfold gauged state renorm
  rw [abs_mul,abs_of_pos (rpow_pos_of_pos ht _),abs_div,abs_of_pos (K_pos ht _),
    mul_left_comm C,← mul_div_assoc C]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h _) (K_pos ht _).le)
    (rpow_nonneg ht.le _)

lemma gauged_sq_mul (f : ℝ → ℝ) (C : ℝ) :
    normSq (fun x => C*f x) = C^2*normSq f := by
  simp only [normSq,mul_pow,integral_const_mul]

lemma dominated_norm (Q : Frame a) (hs : 0 < s) (hT : s ≤ T)
    (k : Killed s T (Mix.potential a) v) (he : v s = fun x => |u s x|)
    (hb : Covered a s (u s)) (hm : Measurable (u T)) (h : ∀ x, |u T x| ≤ C*v T x) :
    MemLp (gauged a u T) 2 m ∧ normSq (gauged a u T) ≤ C^2 * normSq (gauged a u s) := by
  have h₀ : Covered a s (v s) := by rw [he]; exact hb.abs
  obtain ⟨_,H⟩ := h₀.family Q hs k
  have hi := (H.gauged_mem (right_mem_Icc.mpr hT)).const_mul C
  have hd := gauged_domination (hs.trans_le hT) h a
  have hu : MemLp (gauged a u T) 2 m := by
    refine hi.mono' (measurable_const.mul (renorm_meas hm _)).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hd x
  refine ⟨hu,(normSq_mono hu hi hd).trans ?_⟩
  rw [gauged_sq_mul]
  have hk := H.gauged_le hT
  rw [gauged_abs hs he,normSq_abs] at hk
  exact mul_le_mul_of_nonneg_left hk (sq_nonneg _)

theorem regime_norm (Q : Frame a) (H : Regime s T V) (h : Killed s T V u)
    (hc : Cost s T V (Mix.potential a) D) (hb : Covered a s (u s)) :
    MemLp (gauged a u T) 2 m ∧ normSq (gauged a u T) ≤ (exp D)^2 * normSq (gauged a u s) := by
  obtain ⟨v,k,he,hn⟩ := Q.solve (abs_data (h.seg.bb s (left_mem_Icc.mpr H.ht))) H.hs T
  exact dominated_norm Q H.hs H.ht k he hb (h.seg.bb T (right_mem_Icc.mpr H.ht)).meas
    (signed_compare H h k hn (by rw [he]; exact fun _ => le_rfl) hc)

#print axioms StableHeat.Gap.signed_difference
#print axioms StableHeat.Gap.regime_norm
end StableHeat.Gap
