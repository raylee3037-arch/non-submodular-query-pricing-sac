import ExactDistance
import Results

/-!
From actual port bills to the minimax theorem. These specializations use
only the previously defined SAC data. In particular, the height change may
leave a positive debt at the upper endpoint.
-/
namespace Rise
noncomputable section
open Tap
variable {s : ℝ} {A : Family} [∀ n i, AddCommGroup (A n i)]
variable {T : Terms A s (1/4)}
variable {P : Type} [Lattice P] {B : Fold P (unitK s)}

/-- All eight charges, with the common background retained. -/
theorem physical_table (hs : Narrow s)
    (W : DigitSite B 3 (queryHeight s) (responseAt T)) {a z : Level} (hz : a ≤ z) :
    physicalBill T W a z =
      partialBill ((3-(a:ℝ))*unitK s) (queryFee s) (debt T a) (jump T a z) := by
  have tr (k : Level) : responseAt T true k = 0 := after_query T hs k.property.1
  have fl (k : Level) : responseAt T false k = debt T k := old_debt T hs k.property.1
  funext S
  rw [physicalBill,bridgeBill,frame_identity,add_sub_add_left_eq_sub]
  change deltaCost (asSite W (L := queryFee s) rfl) a z
    (decide (target ∈ S)) (decide (held ∈ S)) (decide (extra ∈ S)) = _
  rw [delta_identity _ hz]
  by_cases ha : extra ∈ S <;> by_cases hp : target ∈ S <;> by_cases hd : held ∈ S <;>
    simp [partialBill,ha,hp,hd,tr,fl,jump] <;> ring

theorem query_dominates (hs : Narrow s) : 3 * unitK s ≤ queryFee s := by
  obtain ⟨_,_,hl,hr⟩ := frac_bounds hs
  have hp : 0 < retFrac s := by linarith
  have hu : 0 < leftMin s := by unfold leftMin; linarith [(small_square hs).2]
  have hd : leftMin s ≤ 1/2 := by unfold leftMin; linarith [sq_nonneg s]
  have hh : 6 ≤ queryHeight s := by
    rw [queryHeight,le_div_iff₀ (mul_pos hu hp)]
    linarith only [mul_le_mul_of_nonneg_right hd hp.le,hr]
  exact mul_le_mul_of_nonneg_right (by linarith) (unit_bounds hs.1).1.le

/-- Prove the physical inequalities before applying the abstract criterion. -/
theorem physical_bounds (D : Angular T) (hs : Narrow s) {a z : Level} (hz : a ≤ z) :
    0 ≤ jump T a z ∧ jump T a z ≤ debt T a ∧
    debt T a ≤ (3-(a:ℝ))*unitK s ∧ debt T a ≤ queryFee s := by
  have hm := (debt_lipschitz D hs a.property.1 a.property.2).2
  rw [debt_free D hs (h := 3) (by linarith [(critical_bounds hs).2]),sub_zero] at hm
  have hk := (unit_bounds hs.1).1
  exact ⟨(debt_lipschitz D hs a.property.1 hz).1,
    (jump_upper D a.property.1 hz).trans (min_le_left _ _),hm,
    hm.trans ((mul_le_mul_of_nonneg_right (sub_le_self _ a.property.1) hk.le).trans
      (query_dominates hs))⟩

theorem physical_distance (D : Angular T) (hs : Narrow s)
    (W : DigitSite B 3 (queryHeight s) (responseAt T)) {a z : Level} (hz : a ≤ z) :
    DistanceResult (physicalBill T W a z) (jump T a z) := by
  obtain ⟨h₀,hd,ha,hp⟩ := physical_bounds D hs hz
  rw [physical_table hs W hz]
  exact exact_distance (feasible_of_physical h₀ hd ha hp)

/-- A strictly partial bridge: positive jump and strictly positive residual. -/
theorem partial_bridge_distance (D : Angular T) (hs : Narrow s)
    (W : DigitSite B 3 (queryHeight s) (responseAt T)) {a z : Level}
    (hz : a < z) (hb : (z:ℝ) < critical s) :
    0 < jump T a z ∧ jump T a z < debt T a ∧
    debt T a - jump T a z = debt T z ∧
    DistanceResult (physicalBill T W a z) (jump T a z) := by
  have hh : (a:ℝ) < (z:ℝ) := hz
  exact ⟨(jump_iff D hs a.property.1 hz.le).1.mpr ⟨hh,hh.trans hb⟩,
    sub_lt_self _ (debt_positive D hs z.property.1 hb),by unfold jump; ring,
    physical_distance D hs W hz.le⟩

theorem full_bridge_distance (D : Angular T) (hs : Narrow s)
    (W : DigitSite B 3 (queryHeight s) (responseAt T)) {a z : Level}
    (hz : a ≤ z) (hb : critical s ≤ (z:ℝ)) :
    DistanceResult (physicalBill T W a z) (debt T a) := by
  simpa only [jump,debt_free D hs hb,sub_zero] using physical_distance D hs W hz

theorem physical_exact_iff (D : Angular T) (hs : Narrow s)
    (W : DigitSite B 3 (queryHeight s) (responseAt T)) {a z : Level} (hz : a ≤ z) :
    (FiniteEntropy (physicalBill T W a z) ↔ z = a ∨ critical s ≤ (a:ℝ)) ∧
    (Submodular (physicalBill T W a z) ↔ z = a ∨ critical s ≤ (a:ℝ)) := by
  have h := physical_distance D hs W hz
  rw [finite_entropy_iff_zero h,submodular_iff_zero h,(jump_iff D hs a.property.1 hz).2,
    Subtype.val_inj]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem single_distance (hs : Narrow s) (G : OneGate s) :
    DistanceResult (singleBill G) (oneJump G) := by
  obtain ⟨hl,hu⟩ := single_strong hs G
  have hk := (unit_bounds hs.1).1
  have hd : 0 ≤ oneJump G := by linarith only [hl.lower,hk]
  have he : oneJump G ≤ unitK s := by linarith only [(div_lt_iff₀ hk).mp hu,hk]
  rw [single_table hs G]
  exact tariff_distance hd he he

theorem AC3_distance {U : Terms A (1/128) (1/4)} (D : Angular U)
    {B₀ : Fold P (unitK (1/128))}
    (W : DigitSite B₀ 3 (queryHeight (1/128)) (responseAt U)) :
    DistanceResult (originalAC (asSite W (L := queryFee (1/128)) rfl)) (debt U (5/8)) := by
  have hs : Narrow (1/128) := by norm_num [Narrow]
  have hz : winH ≤ winB := by change (5:ℝ)/8 ≤ 21/8; norm_num
  have hb : critical (1/128) ≤ (winB:ℝ) := by
    change critical (1/128) ≤ 21/8
    linarith [(critical_bounds hs).2]
  exact full_bridge_distance D hs W hz hb

/-- The older Q interface gives a lower bound. Identify the precise upper
threshold it needs, without silently treating that upper bound as data. -/
theorem Q_distance_iff {β : ℝ} (hβ : β = 1/4 ∨ β = 19/64)
    (U : Terms A (1/16) β) {C : ChainRules ((1/16)^3)} (pc : Products U C)
    {D : Fold P (unitK (1/16))} (W : DigitSite D 0 (1/4) (qResponse U)) :
    DistanceResult (originalQ (asSite W (q_digit_price _))) (qResponse U false 0) ↔
      qResponse U false 0 ≤ unitK (1/16)/2 := by
  have hx : qResponse U true 0 = 0 :=
    q_free hβ U (a := 1/4) (by norm_num) le_rfl (Or.inl le_rfl)
  have hy : ∀ l, qResponse U l 3 = 0 := by
    intro l
    unfold qResponse
    exact q_free hβ U (by cases l <;> norm_num) (by norm_num) (Or.inr (by norm_num))
  have hk := (unit_bounds (layoutQ hβ).1).1
  have hd : 0 ≤ qResponse U false 0 := by
    linarith only [hk,(Q_contacts hβ U pc W).lower]
  rw [(original_bills _).1,q_table _ hx hy,← partial_full,distance_iff hd]
  unfold feasibleBill
  rw [le_min_iff]
  constructor
  · rintro ⟨_,⟨ha,_⟩,_⟩
    linarith
  · intro h
    exact ⟨hd,⟨by linarith,by linarith⟩,by linarith⟩

/-- Supply the list order rule at the original digit (before forming any
bridge), as in Angular.order. It gives the stronger bound z ≤ K/4. -/
theorem Q_distance_of_order {β : ℝ} (hβ : β = 1/4 ∨ β = 19/64)
    (U : Terms A (1/16) β) {C : ChainRules ((1/16)^3)} (pc : Products U C)
    {D : Fold P (unitK (1/16))} (W : DigitSite D 0 (1/4) (qResponse U))
    (hord : ∀ d (y : Level), (W false d).packet [] (D.q (flat y)) ≤
      (W true d).packet [] (D.q (flat y))) :
    qResponse U false 0 ≤ unitK (1/16)/4 ∧
    DistanceResult (originalQ (asSite W (q_digit_price _))) (qResponse U false 0) := by
  have hx : qResponse U true 0 = 0 :=
    q_free hβ U (a := 1/4) (by norm_num) le_rfl (Or.inl le_rfl)
  have hm := hord true low
  rw [(W false true).tap,(W true true).tap,digit_price (q_digit_price _),
    digit_price (q_digit_price _)] at hm
  simp only [oldList,low,hx,Bool.false_eq_true,↓reduceIte,zero_mul,zero_add,add_zero] at hm
  exact ⟨hm, (Q_distance_iff hβ U pc W).mpr (by linarith [(unit_bounds (layoutQ hβ).1).1])⟩

end
end Rise
