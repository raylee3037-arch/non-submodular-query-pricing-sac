import Scale

/-!
The inverse experiment fixes h and varies the width. We solve for the
threshold in s². We also track the cancellation of the first correction.
-/
namespace Rise
noncomputable section
open Filter Topology
variable {s h b y : ℝ}

def discAt (y : ℝ) := (16+4*y)^2-48*(1-y)*y
def breakSquare (h : ℝ) :=
  let y := h-5/4
  2*y/(16+4*y+Real.sqrt (discAt y))

theorem inverse_data (hy : 0 ≤ y) (hu : y ≤ 1/12) :
    0 ≤ breakSquare (5/4+y) ∧ breakSquare (5/4+y) ≤ 1/48 ∧
    12*(1-y)*breakSquare (5/4+y)^2-(16+4*y)*breakSquare (5/4+y)+y = 0 := by
  have hd : 0 ≤ discAt y := by unfold discAt; nlinarith
  have hr := Real.sqrt_nonneg (discAt y)
  have hp : 0 < 16+4*y+Real.sqrt (discAt y) := by positivity
  have hs := Real.sq_sqrt hd
  simp only [breakSquare,add_sub_cancel_left]
  refine ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith), ?_⟩
  field_simp
  unfold discAt at *
  linear_combination y*hs

theorem discrepancy (hs : Narrow s) (y : ℝ) :
    ((1-6*s^2)*(1+2*s^2))*(critical s-(5/4+y)) =
      -(12*(1-y)*(s^2)^2-(16+4*y)*s^2+y) := by
  have h₁ : 0 < 1-6*s^2 := by linarith [(small_square hs).2]
  have h₂ : 0 < 1+2*s^2 := by positivity
  unfold critical shiftCoeff
  field_simp
  ring

theorem inverse_threshold (hs : Narrow s) (hl : 5/4 ≤ h) (hu : h ≤ 4/3) :
    (h < critical s ↔ breakSquare h < s^2) ∧
    (h = critical s ↔ breakSquare h = s^2) := by
  let y := h-5/4
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have hm : y ≤ 1/12 := by unfold y;linarith
  have he : 5/4+y = h := by unfold y;ring
  obtain ⟨ha,hb,hc⟩ := inverse_data hy hm
  rw [he] at ha hb hc
  have hi := discrepancy hs y
  rw [he] at hi
  have h₁ : 0 < (1-6*s^2)*(1+2*s^2) :=
    mul_pos (by linarith [(small_square hs).2]) (by positivity)
  have h₂ : 0 < 16+4*y-12*(1-y)*(s^2+breakSquare h) := by
    nlinarith [(small_square hs).2,mul_nonneg hy (add_nonneg (sq_nonneg s) ha)]
  have hx : (1-6*s^2)*(1+2*s^2)*(critical s-h) =
      (16+4*y-12*(1-y)*(s^2+breakSquare h))*(s^2-breakSquare h) := by
    linear_combination hi - hc
  constructor
  · rw [← sub_pos,← mul_pos_iff_of_pos_left h₁,hx,mul_pos_iff_of_pos_left h₂,sub_pos]
  · rw [eq_comm,← sub_eq_zero,← mul_eq_zero_iff_left h₁.ne',hx,
      mul_eq_zero_iff_left h₂.ne',sub_eq_zero,eq_comm]

theorem width_order {r : ℝ} (hr : Narrow r) (hs : Narrow s) :
    (critical r < critical s ↔ r < s) ∧
    (critical r = critical s ↔ r = s) := by
  have ha := critical_bounds hr
  have H := inverse_threshold hs ha.1.le ha.2.le
  have he := (inverse_threshold hr ha.1.le ha.2.le).2.mp rfl
  rw [he] at H
  exact ⟨H.1.trans (by constructor <;> intro h <;> nlinarith [hr.1,hs.1]),
    H.2.trans (by constructor <;> intro h <;> nlinarith [hr.1,hs.1])⟩

theorem last_height (hs : Narrow s) : critical s ≤ 84709/64500 := by
  rw [← critical_examples.1]
  exact le_of_not_gt (fun e => (not_lt.mpr hs.2)
    ((width_order (by norm_num [Narrow]) hs).1.mp e))

variable {A : Family} [∀ n i, AddCommGroup (A n i)] {T : Terms A s (1/4)}

theorem width_test (D : Angular T) (hs : Narrow s) (hl : 5/4 ≤ h)
    (hu : h ≤ 4/3) (hb : h ≤ b) :
    (0 < jump T h b ↔ h < b ∧ breakSquare h < s^2) ∧
    (jump T h b = 0 ↔ b = h ∨ s^2 ≤ breakSquare h) := by
  have hi := inverse_threshold hs hl hu
  have hj := jump_iff D hs (h := h) (by linarith) hb
  have he := not_congr hi.1
  rw [not_lt,not_lt] at he
  rwa [hi.1, he] at hj

def firstApprox (s : ℝ) := 5/4+16*s^2
def nextShift (s : ℝ) := (52+192*s^2)/((1-6*s^2)*(1+2*s^2))

theorem shift_second (hs : Narrow s) :
    critical s-firstApprox s = s^4*nextShift s ∧ 52 < nextShift s ∧ nextShift s < 54 := by
  obtain ⟨hp,hq⟩ := small_square hs
  have hd : 0 < (1-6*s^2)*(1+2*s^2) := mul_pos (by linarith) (by positivity)
  have he : (1-6*s^2)*(1+2*s^2)*shiftCoeff s = 16-12*s^2 := mul_div_cancel₀ _ hd.ne'
  have ht : (1-6*s^2)*(1+2*s^2)*nextShift s = 52+192*s^2 := mul_div_cancel₀ _ hd.ne'
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ hd.ne'
    unfold critical firstApprox
    linear_combination s^2*he - s^4*ht
  · rw [nextShift,lt_div_iff₀ hd]
    nlinarith
  · rw [nextShift,div_lt_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left hq hp.le]

theorem second_shift_limit :
    Tendsto (fun s : ℝ => (critical s-firstApprox s)/s^4) (𝓝[>] 0) (𝓝 52) := by
  have hc : ContinuousAt nextShift 0 := by
    unfold nextShift
    fun_prop (disch := norm_num)
  have ht : Tendsto nextShift (𝓝[>] 0) (𝓝 52) := by
    rw [← show nextShift 0 = 52 by norm_num [nextShift]]
    exact hc.continuousWithinAt
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/16))]
      with s (hs : 0 < s) hu
  rw [(shift_second ⟨hs,hu⟩).1,mul_div_cancel_left₀ _ (pow_ne_zero _ hs.ne')]

theorem sixth_power (D : Angular T) (F : FreshInputs D) (hs : Narrow s) (hb : critical s ≤ b) :
    (1/2^1373)*(52^2*s^6) < jump T (firstApprox s) b /unitK s ∧
    jump T (firstApprox s) b /unitK s < 54^2*s^6 := by
  obtain ⟨hi,hl,hu⟩ := shift_second hs
  have hp := hs.1
  have h₁ : 0 < s^4 := by positivity
  have h₂ : 0 < nextShift s := by linarith
  have hh : firstApprox s < critical s := sub_pos.mp (hi.trans_gt (mul_pos h₁ h₂))
  have hw : critical s-firstApprox s < s^2 := by
    rw [hi]
    have hn : s^2*nextShift s < 1 := by
      nlinarith [(small_square hs).2,mul_lt_mul_of_pos_left hu (small_square hs).1]
    exact lt_of_eq_of_lt (by ring : s^4*nextShift s = s^2*(s^2*nextShift s))
      (mul_lt_of_lt_one_right (small_square hs).1 hn)
  have ha := quadratic_window D F hs hh hw hb
  have he : (critical s-firstApprox s)^2/s^2 = (nextShift s)^2*s^6 := by
    rw [hi,div_eq_iff (by positivity : s^2 ≠ 0)]
    ring
  rw [he] at ha
  exact ⟨lt_of_lt_of_le (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right (by nlinarith : (52:ℝ)^2 < nextShift s^2)
      (by positivity)) (by positivity)) ha.1,
    lt_of_le_of_lt ha.2 (mul_lt_mul_of_pos_right
      (by nlinarith : nextShift s^2 < (54:ℝ)^2) (by positivity))⟩

end
end Rise
