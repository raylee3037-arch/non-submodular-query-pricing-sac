import Route

/-!
The two actual mod-4 returns. The whole-query lift is the one fixed
in AC3. Its formula uses worst-case scalar shares only for this lift.
-/
namespace Rise
noncomputable section
open Slot

variable {s h a : ℝ}
variable {A : Family} [∀ n i, AddCommGroup (A n i)]

def queryHeight (s : ℝ) := (3-3*(1-leftMin s)*retFrac s)/(leftMin s*retFrac s)
def queryFee (s : ℝ) := (queryHeight s-3)*unitK s

theorem layout_narrow (hs : Narrow s) : Layout s (1/4) := by
  obtain ⟨hp,hm⟩ := small_square hs
  have hx := hs.1
  refine ⟨hx,by norm_num,by norm_num,single_legal hs,?_⟩
  unfold Legal bwd
  dsimp only
  rw [show s/((1:ℝ)-1/4) = 4*s/3 by ring,abs_of_nonneg (show 0 ≤ (0:ℝ) - -(4*s/3) by linarith)]
  have hl := mul_le_mul_of_nonneg_left hm hx.le
  refine ⟨pow_pos hx 3, by linarith, by ring, by ring, by linarith, by linarith, Or.inr ?_⟩
  constructor <;> linarith

theorem safe_from_X (hs : Narrow s) : Pass (fwd s) 3 0 (7/5) := by
  apply pass_left (by norm_num)
  simp only [fwd]
  linarith [(small_square hs).2]

theorem safe_from_Y (hs : Narrow s) : Pass (fwd s) 0 3 (7/5) := by
  apply pass_right (by norm_num)
  simp only [fwd]
  linarith [(small_square hs).2]

theorem safe_return (hs : Narrow s) : Pass (bwd s (1/4)) (7/5) 0 (1/4) := by
  apply pass_left (by norm_num)
  simp only [bwd]
  linarith [(small_square hs).2]

theorem query_data (hs : Narrow s) :
    3 ≤ queryHeight s ∧ Pass (fwd s) (queryHeight s) 3 (3/retFrac s) ∧
    Pass (bwd s (1/4)) (3/retFrac s) 0 3 := by
  obtain ⟨_,_,hl,hr⟩ := frac_bounds hs
  have hp : 0 < retFrac s := by linarith
  have hu : 0 < leftMin s := by unfold leftMin; linarith [(small_square hs).2]
  have he : queryHeight s*(leftMin s*retFrac s) = 3-3*(1-leftMin s)*retFrac s :=
    div_mul_cancel₀ _ (mul_pos hu hp).ne'
  have hq : 3 ≤ queryHeight s := by
    rw [queryHeight, le_div_iff₀ (mul_pos hu hp)]
    linarith
  refine ⟨hq, pass_left hq ?_, pass_left (by positivity) ?_⟩
  · rw [div_le_iff₀ hp]
    change 3 ≤ (3+(1/2-2*(s^2/2))*(queryHeight s-3))*retFrac s
    unfold leftMin at he
    linarith only [he]
  · change 3 ≤ 0+(1/4-2*((1-1/4)*s^2))*(3/retFrac s-0)
    rw [show (1:ℝ)/4-2*((1-1/4)*s^2) = retFrac s by unfold retFrac; ring]
    rw [zero_add, sub_zero, mul_div_cancel₀ _ hp.ne']

theorem ac3_lift : queryHeight (1/128) = liftHeight ∧
    queryFee (1/128) = raisePrice (unitK (1/128)) := by
  have hh : queryHeight (1/128) = liftHeight := by
    norm_num [queryHeight,liftHeight,g,u,v,leftMin,backMin,retFrac]
  exact ⟨hh, by rw [queryFee,hh]; rfl⟩

variable (T : Terms A s (1/4))

def core (h : ℝ) (w₁ w₂ : A false W) :=
  turn T (turn T (T.leaf X 0 3) (T.leaf Y 0 3) w₁) (T.leaf Y 1 h) w₂
def diagonal (h : ℝ) := core T h (T.leaf W 0 0) (T.leaf W 0 0)
def debt (h : ℝ) := T.fee (diagonal T h) (1/4)

theorem first_supplied (hs : Narrow s) (hh : 0 ≤ h) :
    T.tap (firstReturn T (1/4) 3) (1/4) ∧
    T.tap (turn T (digit T X 3 (1/4)) (digit T Y 3 h) (digit T W 0 0)) (1/4) := by
  suffices u : ∀ j : ℝ, 0 ≤ j →
      T.tap (turn T (digit T X 3 (1/4)) (digit T Y 3 j) (digit T W 0 0)) (1/4) from
    ⟨u 0 le_rfl, u h hh⟩
  intro j hj
  rw [digit, split_left, red_digit, red_digit]
  exact T.add
    (turn_supply T (T.at_lift _ _ _) (digit_base T (by norm_num) hj)
      (digit_base T le_rfl le_rfl) (safe_from_X hs) (safe_return hs))
    (T.at_dbl (turn_supply T (T.lower (T.at_leaf _ _ _) (by norm_num)) (T.at_leaf _ _ _)
      (T.at_leaf _ _ _) (safe_from_Y hs) (safe_return hs)))

theorem reduce_second (hs : Narrow s) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    T.fee (secondReturn T a h) (1/4) =
      T.fee (repeated T (T.leaf X 0 a) (T.leaf Y 0 3) (T.leaf Y 1 h) (T.leaf W 0 0)) (1/4) := by
  let x := digit T X a (1/4)
  let y := digit T Y 3 h
  let w := digit T W 0 0
  have hw : T.tap w 0 := digit_base T le_rfl le_rfl
  have hf : T.tap (turn T x y w) 0 :=
    turn_supply T (digit_base T ha (by norm_num)) (digit_base T (by norm_num) hh) hw
      (pass_left (c := 0) le_rfl (by simp)) (pass_left le_rfl (by simp))
  have hb : T.tap (turn T (turn T x y w) (T.lift Y 0 3) w) (1/4) :=
    turn_supply T hf (T.at_lift _ _ _) hw (safe_from_Y hs) (safe_return hs)
  change T.fee (turn T (turn T x y w) (T.lift Y 0 3 + T.dbl Y (T.leaf Y 1 h)) w) _ = _
  rw [split_right,T.remove hb,T.inject,red_turn]
  simp only [x,y,w,red_digit,repeated]

theorem old_debt (hs : Narrow s) (hh : 0 ≤ h) :
    T.fee (secondReturn T 3 h) (1/4) = debt T h :=
  reduce_second T hs (by norm_num) hh

theorem after_query (hs : Narrow s) (hh : 0 ≤ h) :
    T.fee (secondReturn T (queryHeight s) h) (1/4) = 0 := by
  obtain ⟨ha,h₁,h₂⟩ := query_data hs
  rw [reduce_second T hs (by linarith) hh]
  have hw := T.at_leaf W 0 0
  have hr := turn_supply T (T.at_leaf X 0 _) (T.at_leaf Y 0 _) hw h₁ h₂
  exact T.free (turn_supply T hr (T.lower (T.at_leaf _ _ _) hh) hw (safe_from_X hs) (safe_return hs))

end
end Rise
