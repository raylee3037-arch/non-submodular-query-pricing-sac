import Scale
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
At the cutoff the price has zero first derivative. Its second-order quotient
cannot have a two-sided limit. Thus the bounds even detect a change of
regularity at the exact boundary without assuming a price formula.
-/
namespace Rise
noncomputable section
open Filter Topology
variable {A : Family} [∀ n i, AddCommGroup (A n i)]
variable {s h b : ℝ} {T : Terms A s (1/4)}

theorem fall_until (D : Angular T) (hs : Narrow s) (hh : 0 ≤ h)
    (hb : h < b) (ht : h < critical s) : debt T b < debt T h :=
  sub_pos.mp ((jump_iff D hs hh hb.le).1.mpr ⟨hb,ht⟩)

theorem debt_lipschitz (D : Angular T) (hs : Narrow s) (hh : 0 ≤ h) (hb : h ≤ b) :
    0 ≤ debt T h-debt T b ∧ debt T h-debt T b ≤ (b-h)*unitK s := by
  have u := (jump_upper D hh hb).trans (min_le_right _ _)
  refine ⟨?_,u⟩
  rcases hb.eq_or_lt with he|he
  · rw [he,sub_self]
  rcases lt_or_ge h (critical s) with hl|hl
  · exact sub_nonneg.mpr (fall_until D hs hh he hl).le
  rw [debt_free D hs hl,debt_free D hs (hl.trans hb),sub_self]

theorem left_window (hs : Narrow s) :
    ∀ᶠ h : ℝ in 𝓝[<] (critical s), h < critical s ∧ critical s-h < s^2 ∧ 0 ≤ h := by
  have hl := (critical_bounds hs).1
  have he := (small_square hs).1
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds
      (show critical s-s^2 < critical s by linarith))] with h (hh : h < critical s) ha
  exact ⟨hh,by linarith,by linarith [(small_square hs).2]⟩

theorem debt_top (D : Angular T) (hs : Narrow s) (hh : 0 ≤ h)
    (hc : h < critical s) (hw : critical s-h < s^2) :
    debt T h ≤ (unitK s/s^2)*(critical s-h)^2 := by
  have hu := scale_upper D hs hh hc.le hc
  rw [full_bridge_scale hs hc le_rfl,ite_eq_right (not_le.mpr hw),
    jump,debt_free D hs le_rfl,sub_zero] at hu
  exact hu.trans_eq (by ring)

theorem flat_at_cut (D : Angular T) (hs : Narrow s) :
    HasDerivAt (debt T) 0 (critical s) := by
  have hz := debt_free D hs (h := critical s) le_rfl
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · have he : Tendsto (fun h : ℝ => unitK s/s^2*(h-critical s)) (𝓝[<] critical s) (𝓝 0) := by
      have hc : ContinuousAt (fun h : ℝ => unitK s/s^2*(h-critical s)) (critical s) := by
        fun_prop
      simpa [ContinuousWithinAt] using (hc.continuousWithinAt (s := Set.Iio (critical s)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds ?_ ?_
    · filter_upwards [left_window hs] with h hx
      rw [slope_def_field,hz,sub_zero,le_div_iff_of_neg (sub_neg.mpr hx.1)]
      exact (debt_top D hs hx.2.2 hx.1 hx.2.1).trans_eq (by ring)
    · filter_upwards [left_window hs] with h hx
      rw [slope_def_field,hz,sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (debt_nonneg D h) (sub_nonpos.mpr hx.1.le)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : critical s < h)
    simp [slope_def_field,hz,debt_free D hs hh.le]

theorem no_common_quadratic (D : Angular T) (F : FreshInputs D) (hs : Narrow s)
    (q : ℝ) :
    ¬ Tendsto (fun h => debt T h / (h-critical s)^2) (𝓝[≠] critical s) (𝓝 q) := by
  intro ht
  have hr := ht.mono_left (nhdsGT_le_nhdsNE (a := critical s))
  have hr₀ : Tendsto (fun h => debt T h / (h-critical s)^2)
      (𝓝[>] critical s) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : critical s < h)
    simp [debt_free D hs hh.le]
  have hq : q = 0 := tendsto_nhds_unique hr hr₀
  have hl := ht.mono_left (nhdsLT_le_nhdsNE (a := critical s))
  have hk := (unit_bounds hs.1).1
  have hd : 0 < 1/2^1373*(unitK s/s^2) := by
    have hs₀ := hs.1
    positivity
  have hu : 1/2^1373*(unitK s/s^2) ≤ q := by
    apply ge_of_tendsto hl
    filter_upwards [left_window hs] with h hx
    have ha := (quadratic_window D F hs hx.1 hx.2.1 (b := critical s) le_rfl).1
    rw [jump,debt_free D hs le_rfl,sub_zero,le_div_iff₀ hk] at ha
    rw [le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.1.ne))]
    rw [← uniform_factor] at ha ⊢
    exact le_trans (le_of_eq (by ring)) ha
  exact (not_le.mpr hd) (hu.trans_eq hq)

end
end Rise
