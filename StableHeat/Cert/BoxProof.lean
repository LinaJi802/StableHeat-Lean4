import StableHeat.Cert.Enclosure

/-! First-exit argument. Strict inclusion makes the rectangular state
constraint invariant over the entire time slab, not just the two endpoints. -/
noncomputable section
namespace StableHeat.Cert
open Set Filter Topology

namespace Box
lemma closed (d : Box) : IsClosed {v : Vec | d.Holds v} := by
  have e : {v : Vec | d.Holds v} =
      ⋂ i : Coord, (fun v : Vec => v i * (scale:ℝ)) ⁻¹'
        Icc ((d.get i).lo : ℝ) ((d.get i).hi : ℝ) := by
    ext v
    simp only [Set.mem_ofPred_eq, Holds, I.Holds, I.Brackets,mem_iInter,mem_preimage,mem_Icc]
  rw [e]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)

lemma Inner.nhds {d : Box} {v : Vec} (h : d.Inner v) : {z : Vec | d.Holds z} ∈ 𝓝 v := by
  change ∀ᶠ z in 𝓝 v, ∀ i, (d.get i).Holds (z i)
  apply eventually_all.mpr
  intro i
  have hc : Continuous (fun z : Vec => z i * (scale:ℝ)) := by fun_prop
  exact hc.continuousAt (Icc_mem_nhds (h i).1 (h i).2)
end Box

lemma time_lt (k : ℕ) : timeAt k < timeAt (k+1) := by
  rw [time_succ]; exact lt_add_of_pos_right _ step_pos

lemma time_mono : Monotone timeAt := (strictMono_nat_of_lt_succ time_lt).monotone
@[simp] lemma time_zero : timeAt 0 = 0 := by simp [timeAt]
@[simp] lemma time_final : timeAt 500 = 10 := by norm_num [timeAt,step]

lemma rhsJ_zero (a x : ℝ) (v : Vec) :
    rhsJ a x (fun _ => v) 0 = rhs a x v := by
  ext i
  fin_cases i <;> simp [rhsJ,conv,constJ,timeJ,rhs] <;> ring

variable {a w : ℝ} {A : ℤ} {k : ℕ} {y d : Box}

lemma image_contains (ha : Represents A a) {z : Vec} (hy : y.Holds z)
    (i : Coord) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (timeAt k) (timeAt (k+1))) {v : Vec} (hd : d.Holds v) :
    ((imageBox A k y d).get i).Holds (z i + r * (step * rhs a t v i)) := by
  have h := rhsBox_holds ha (slab_holds ht) (n := 0) (b := fun _ => d)
    (z := fun _ => v) (fun _ _ => hd)
  rw [rhsJ_zero] at h
  rw [imageBox,Box.get_zip,Box.get_map,nextCoeff,Box.get_map]
  apply (hy i).add
  apply I.Holds.segment _ hr
  have he := (h i).quo (n := 50*((0:ℤ)+1)) (by norm_num)
  push_cast at he
  simpa [step, div_eq_mul_inv,mul_comm] using he

lemma fits_start (h : (imageBox A k y d).fits d = true)
    {z : Vec} (hy : y.Holds z) : d.Inner z := by
  apply Box.Holds.inner _ h
  intro i
  rw [imageBox,Box.get_zip,Box.get_map]
  have h' : ∀ e : I, (I.zero.hull e).Holds 0 := by
    intro e
    simp [I.Holds,I.Brackets,I.hull,I.zero,I.pt]
  simpa only [add_zero] using (hy i).add (h' ((nextCoeff A (slab k) (fun _ => d) 0).get i))

namespace Curve
variable (P : Curve a w)

lemma whole_slab (ha : Represents A a)
    (ht : Icc (timeAt k) (timeAt (k+1)) ⊆ window)
    (hy : y.Holds (P.y (timeAt k))) (hc : d.cap = true)
    (hfit : (imageBox A k y d).fits d = true) :
    ∀ t ∈ Icc (timeAt k) (timeAt (k+1)), d.Holds (P.y t) := by
  let s := {v : Vec | d.Holds v}
  let E := P.y ⁻¹' s
  have closed : IsClosed (E ∩ Icc (timeAt k) (timeAt (k+1))) := by
    rw [inter_comm]
    exact (P.smooth.continuousOn.mono ht).preimage_isClosed_of_isClosed isClosed_Icc d.closed
  have hs := fits_start hfit hy
  suffices incl : Icc (timeAt k) (timeAt (k+1)) ⊆ E from fun t h => incl h
  refine closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hs.holds ?_
  intro t ht' sofar
  have htmem := ht (show t ∈ Icc (timeAt k) (timeAt (k+1)) from ⟨ht'.1,ht'.2.le⟩)
  have cont : ContinuousAt P.y t := P.smooth.continuousOn.continuousAt (isOpen_Ioo.mem_nhds htmem)
  suffices hin : d.Inner (P.y t) from mem_nhdsWithin_of_mem_nhds (cont hin.nhds)
  rcases ht'.1.eq_or_lt with h | h
  · rw [← h]; exact hs
  apply Box.Holds.inner _ hfit
  intro i
  have sub : Icc (timeAt k) t ⊆ Icc (timeAt k) (timeAt (k+1)) :=
    Icc_subset_Icc_right ht'.2.le
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (P.atCoord i)
    (fun r => rhs a r (P.y r) i) h
    ((P.coordSmooth i).continuousOn.mono (sub.trans ht)) (by
      intro r hr
      have e : d.Holds (P.y r) := sofar (Ioo_subset_Icc_self hr)
      exact hasDerivAt_pi.mp (P.ode r (ht (sub (Ioo_subset_Icc_self hr))) (e.norm_lt hc).le) i)
  let r := (t - timeAt k)/step
  have hr : r ∈ Icc (0:ℝ) 1 := by
    refine ⟨(div_pos (sub_pos.mpr h) step_pos).le, (div_le_iff₀ step_pos).mpr ?_⟩
    have lt := ht'.2
    rw [time_succ] at lt
    linarith
  have aux := image_contains ha hy i hr (sub (Ioo_subset_Icc_self hx))
    (show d.Holds (P.y x) from sofar (Ioo_subset_Icc_self hx))
  have heq : P.y (timeAt k) i + r * (step * rhs a x (P.y x) i) = P.y t i := by
    rw [he]
    unfold r atCoord
    have h' := sub_pos.mpr h
    have hp := step_pos
    field_simp
    ring
  rwa [heq] at aux

end Curve
end StableHeat.Cert
