import StableHeat.Loeb.UI

/-! Passage of first moments and L¹ distances to the joint limit. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {X Y : ℕ → Ω → ℝ} {x y : Sample Ω → ℝ} {C ε : ℝ}


def clip (C r : ℝ) := max (-C) (min C r)
lemma clip_bound (hc : 0 ≤ C) (r) : |clip C r| ≤ C :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
lemma clip_dev (hc : 0 ≤ C) (r) : |r - clip C r| ≤ max (|r| -C) 0 := by
  unfold clip; rw [abs_le]
  have := le_abs_self r
  have := neg_le_abs r
  constructor <;> grind
lemma clip_cont (c) : Continuous (clip c) := by unfold clip; fun_prop

lemma clip_mean {f : Ω → ℝ} (hc : 0 ≤ C) (hi : Integrable f P)
    (hb : Budget P (fun ω => max (|f ω| -C) 0) ε) :
    |(∫ ω, f ω ∂P) - ∫ ω, clip C (f ω) ∂P| ≤ ε := by
  have hu : Integrable (fun ω => clip C (f ω)) P :=
    Integrable.of_bound ((clip_cont C).comp_aestronglyMeasurable hi.1) C
      (ae_of_all _ fun _ => by rw [norm_eq_abs]; exact clip_bound hc _)
  rw [← integral_sub hi hu]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono (hi.sub hu).abs hb.int (fun _ => clip_dev hc _)).trans hb.le)

theorem UI.expect (h : UI P X) (ht : Tracks P X x) (hx : Measurable x) :
    Tendsto (fun n => ∫ ω, X n ω ∂P) L (𝓝 (∫ w, x w ∂law P)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he' : 0 < ε/3 := by positivity
  obtain ⟨C,hC,hb⟩ := h.2 _ he'
  have hm := (clip_cont C).measurable
  have hd := (ht.map (clip_cont C)).expect (fun n => hm.comp (h.meas n)) (hm.comp hx)
    (fun _ _ => clip_bound hC _)
  have hm' : Continuous (fun r : ℝ => max (|r| -C) 0) := by fun_prop
  have hb' := (ht.map hm').fatou (fun n => hm'.measurable.comp (h.meas n))
    (hm'.measurable.comp hx) (Eventually.of_forall hb)
  have hy := clip_mean hC (h.st_int ht hx) hb'
  filter_upwards [Metric.tendsto_nhds.mp hd _ he'] with n hn
  have hu := clip_mean hC (h.int n) (hb n)
  rw [Real.dist_eq] at hn ⊢
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp hu).1,(abs_le.mp hy).2,(abs_lt.mp hn).1],
    by linarith [(abs_le.mp hu).2,(abs_le.mp hy).1,(abs_lt.mp hn).2]⟩

lemma UI.bounded (hm : ∀ n, Measurable (X n)) (hb : ∀ n ω, |X n ω| ≤ C) : UI P X := by
  refine UI.of_approx hm fun ε he => ⟨max C 0,le_max_right _ _,X,fun n ω =>
    (hb n ω).trans (le_max_left _ _),fun n => ?_⟩
  simpa using (Budget.constant P (show 0 ≤ (0 : ℝ) from le_rfl)).bigger (c := ε) (by simpa using he.le)

omit [IsProbabilityMeasure P] in
lemma UI.approx (hm : ∀ n, Measurable (X n))
    (he : ∀ ε : ℝ, 0 < ε → ∃ Y, UI P Y ∧ ∀ n, Budget P (fun ω => |X n ω - Y n ω|) ε) :
    UI P X := by
  refine ⟨hm,fun ε hε => ?_⟩
  obtain ⟨Y,hY,hy⟩ := he _ (half_pos hε)
  obtain ⟨C,hC,hb⟩ := hY.2 _ (half_pos hε)
  refine ⟨C,hC,fun n => (((hy n).add (hb n)).bigger (add_halves ε).le).mono
    (((mabs hm n).sub measurable_const).max measurable_const)
    (ae_of_all _ fun _ => le_max_right _ _) (ae_of_all _ fun ω => ?_)⟩
  dsimp only
  exact max_le (by linarith [abs_sub_abs_le_abs_sub (X n ω) (Y n ω),le_max_left (|Y n ω| -C) 0])
    (add_nonneg (abs_nonneg _) (le_max_right _ _))

end StableHeat.Loeb
