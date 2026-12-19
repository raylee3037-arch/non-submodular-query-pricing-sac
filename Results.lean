import Payments
import AtCut
import Width
import OneInterval

/-!
Main entry point for the variable-height two-port experiment. All
SAC interfaces are ordinary explicit arguments. In particular, no
height threshold or lower estimate is included in the data.
-/
namespace Rise
noncomputable section
open Tap
variable {s : ℝ} {A : Family} [∀ n i, AddCommGroup (A n i)]
variable {T : Terms A s (1/4)}
variable {P : Type} [Lattice P] {B : Fold P (unitK s)}

def physicalBill (T : Terms A s (1/4)) (W : DigitSite B 3 (queryHeight s) (responseAt T))
    (a z : Level) := bridgeBill T (asSite W (L := queryFee s) rfl) a z

def riseOverK (s : ℝ) (F : Bill) := ((quote F).late-(quote F).early)/unitK s

/-- The sign does not require any of the supplementary quantitative tests. -/
theorem price_law (D : Angular T) (hs : Narrow s)
    (W : DigitSite B 3 (queryHeight s) (responseAt T)) {a z : Level} (hz : a ≤ z) :
    let F := physicalBill T W a z
    quote F = ⟨queryFee s-debt T a,queryFee s-debt T z⟩ ∧
    riseOverK s F = (debt T a-debt T z)/unitK s ∧
    (0 < riseOverK s F ↔ a < z ∧ (a:ℝ) < critical s) ∧
    (riseOverK s F = 0 ↔ z = a ∨ critical s ≤ (a:ℝ)) ∧
    (a < z → (a:ℝ) < critical s → ¬Submodular F) := by
  have hk := (unit_bounds hs.1).1
  have hu := bridge_critical D hs W hz
  have hi : riseOverK s (physicalBill T W a z) = jump T a z/unitK s := by
    rw [riseOverK,physicalBill,hu.2.2.1]
  refine ⟨bridge_quote hs _ hz,hi,?_,?_,hu.2.2.2.2.2⟩
  · rw [hi,lt_div_iff₀ hk,zero_mul]
    exact (jump_iff D hs a.property.1 (b := z) hz).1
  · rw [hi,div_eq_zero_iff,or_iff_left hk.ne',(jump_iff D hs a.property.1 (b := z) hz).2,
      Subtype.val_inj]

theorem price_window (D : Angular T) (R : FirstTests D) (hs : Narrow s) (hs' : s ≤ 1/128)
    (W : DigitSite B 3 (queryHeight s) (responseAt T)) {a z : Level} (hz : a < z)
    (ha : (a:ℝ) < critical s) :
    priceScale s a z/10^60 < riseOverK s (physicalBill T W a z) ∧
      riseOverK s (physicalBill T W a z) ≤ priceScale s a z := by
  rw [(price_law D hs W hz.le).2.1]
  exact sharp_scale D R hs hs' a.property.1 ha hz

theorem AC3_interval {U : Terms A (1/128) (1/4)} (D : Angular U)
    (E : DirectTrials U D.chains) (C : VerticalMasks D)
    {B₀ : Fold P (unitK (1/128))}
    (W : DigitSite B₀ 3 (queryHeight (1/128)) (responseAt U)) :
    let F := originalAC (asSite W (L := queryFee (1/128)) rfl)
    let r := raisePrice (unitK (1/128))
    quote F = ⟨r-debt U (5/8),r⟩ ∧ ¬Submodular F ∧
    0.03690393 < riseOverK (1/128) F ∧ riseOverK (1/128) F < 0.07819271 := by
  have hs : Narrow (1/128) := by norm_num [Narrow]
  have hz : winH < winB := by change (5:ℝ)/8 < 21/8;norm_num
  have ha : (winH:ℝ) < critical (1/128) := by
    change 5/8 < critical (1/128)
    linarith [(critical_bounds hs).1]
  have hb : critical (1/128) ≤ (winB:ℝ) := by
    change critical (1/128) ≤ 21/8
    linarith [(critical_bounds hs).2]
  have hq := price_law D hs W hz.le
  have ha' := hq.1
  rw [debt_free D hs hb,sub_zero,ac3_lift.2] at ha'
  refine ⟨ha',hq.2.2.2.2 hz ha,?_⟩
  change 0.03690393 < riseOverK (1/128) (physicalBill U W winH winB) ∧
    riseOverK (1/128) (physicalBill U W winH winB) < 0.07819271
  rw [hq.2.1]
  exact actual_payment D E C

theorem W5_resolution {U : Terms A wFiveScale (1/4)} (D : Angular U)
    (R : FirstTests D) (C : VerticalMasks D) :
    let d := U.fee (secondReturn U 3 (5/4)) (1/4)
    5/4 < critical wFiveScale ∧ critical wFiveScale < 21/16 ∧
    32/10^70 < d/unitK wFiveScale ∧ d/unitK wFiveScale < 1034/10^27 := by
  refine ⟨?_,?_,grid_payment D R C⟩ <;> rw [critical_examples.2.2] <;> norm_num

open Slot
/-- Supply of the binary remainder provides a direct tap on the original
modulo-four return, without any converse to the rule 'supplied implies free'. -/
theorem carry_to_second (hs : Narrow s) {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hg : T.tap (repeated T (T.leaf X 0 a) (T.leaf Y 0 3) (T.leaf Y 1 h)
      (T.leaf Slot.W 0 0)) (1/4)) :
    T.tap (secondReturn T a h) (1/4) := by
  let x := digit T X a (1/4)
  let y := digit T Y 3 h
  let w := digit T Slot.W 0 0
  have hw : T.tap w 0 := digit_base T le_rfl le_rfl
  have hl : T.tap (turn T x y w) 0 :=
    turn_supply T (digit_base T ha (by norm_num)) (digit_base T (by norm_num) hh) hw
      (pass_left (c := 0) le_rfl (by simp)) (pass_left le_rfl (by simp))
  have hb := turn_supply T hl (T.at_lift Y 0 3) hw (safe_from_Y hs) (safe_return hs)
  change T.tap (turn T (turn T x y w) (T.lift Y 0 3 + T.dbl Y (T.leaf Y 1 h)) w) _
  rw [split_right]
  refine T.add hb (T.at_dbl ?_)
  rw [red_turn]
  simpa only [x,y,w,red_digit,repeated] using hg

theorem second_after_lift (hs : Narrow s) {h : ℝ} (hh : 0 ≤ h) :
    T.tap (secondReturn T (queryHeight s) h) (1/4) := by
  obtain ⟨ha,h₁,h₂⟩ := query_data hs
  apply carry_to_second hs (by linarith) hh
  have hw := T.at_leaf Slot.W 0 0
  have hr := turn_supply T (T.at_leaf X 0 _) (T.at_leaf Y 0 _) hw h₁ h₂
  exact turn_supply T hr (T.lower (T.at_leaf _ _ _) hh) hw (safe_from_X hs) (safe_return hs)

/-- All three decisions on the physical return. This includes a positive
supply certificate at equality, as well as the price converse. -/
theorem second_cut (D : Angular T) (hs : Narrow s) {h : ℝ} (hh : 0 ≤ h) :
    (T.tap (secondReturn T 3 h) (1/4) ↔ critical s ≤ h) ∧
    (0 < T.fee (secondReturn T 3 h) (1/4) ↔ h < critical s) ∧
    (T.fee (secondReturn T 3 h) (1/4) = 0 ↔ critical s ≤ h) := by
  have hc := cutoff D hs hh
  rw [old_debt T hs hh]
  refine ⟨⟨fun hx => hc.2.mp ((old_debt T hs hh).symm.trans (T.free hx)),?_⟩,hc⟩
  intro h₀
  have ht : 1/4 ≤ fourHeight s (critical s) 0 0 :=
    not_lt.mp (mt (height_iff hs).mp (lt_irrefl _))
  obtain ⟨hl,hu⟩ := critical_bounds hs
  have hf : (diagRoute D h).last.fed (level (1/4)) :=
    route_floor hs (lowerThird (diagRoute D h) h₀) (by linarith) hu.le le_rfl
      (by norm_num) le_rfl (by norm_num) ht
  apply carry_to_second hs (by norm_num) hh
  exact (D.name h 0 0 _ _ (T.at_leaf Slot.W 0 0) (T.at_leaf Slot.W 0 0)).vertical _ hf

end
end Rise
