import ExactDistance
import Mathlib.Analysis.Normed.Group.Tannery

/-!
The real-valued countable entropic region. Take Ω to be the joint outcomes,
with finite joint entropy. Truncate the distribution, condition on the finite
set and multiply the finite entropy by its probability. The information of
each retained observation is dominated by that of its full outcome.
-/
namespace Rise
noncomputable section
open Filter Topology Finset Real
open scoped Classical

structure DiscreteLaw (Ω : Type) where
  weight : Ω → ℝ
  nonneg : ∀ w, 0 ≤ weight w
  total : HasSum weight 1
  finiteH : Summable (fun w => negMulLog (weight w))

variable {Ω A B : Type} (P : DiscreteLaw Ω)

def fibreTerm (X : Ω → A) (w v : Ω) := if X v = X w then P.weight v else 0

def infoTerm (X : Ω → A) (w : Ω) :=
  -P.weight w * log (∑' v, fibreTerm P X w v)

def discreteBill (X : Tap → Ω → B) : Bill := fun S => ∑' w, infoTerm P (observe X S) w

def CountableEntropy (G : Bill) : Prop :=
  ∃ (Ω B : Type) (_ : Countable Ω) (_ : Countable B) (P : DiscreteLaw Ω)
    (X : Tap → Ω → B), G = discreteBill P X

theorem finite_to_countable {G : Bill} (h : FiniteEntropy G) : CountableEntropy G := by
  obtain ⟨Ω,B,_,P,X,_,rfl⟩ := h
  let Q : DiscreteLaw Ω :=
    ⟨P.weight,P.nonneg,by simpa [P.total] using hasSum_fintype P.weight, Summable.of_finite⟩
  refine ⟨Ω,B,inferInstance,inferInstance,Q,X,?_⟩
  funext S
  simp only [discreteBill,infoTerm,fibreTerm,tsum_fintype,Q,entropyBill,obsH,atomMass]
  apply sum_congr rfl
  intro w _
  congr 2
  apply sum_congr rfl
  intro v _
  by_cases he : observe X S v = observe X S w <;> simp [he]

theorem fibre_bounds (X : Ω → A) (w v : Ω) :
    0 ≤ fibreTerm P X w v ∧ fibreTerm P X w v ≤ P.weight v := by
  unfold fibreTerm
  split <;> simp [P.nonneg v]

theorem fibre_summable (X : Ω → A) (w : Ω) : Summable (fibreTerm P X w) :=
  Summable.of_nonneg_of_le (fun v => (fibre_bounds P X w v).1)
    (fun v => (fibre_bounds P X w v).2) P.total.summable

theorem info_bounds {p q : ℝ} (hp : 0 ≤ p) (hl : p ≤ q) (hu : q ≤ 1) :
    0 ≤ -p * log q ∧ -p * log q ≤ negMulLog p := by
  refine ⟨mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp) (log_nonpos (hp.trans hl) hu),?_⟩
  rcases hp.eq_or_lt with he | he
  · simp [← he]
  · exact mul_le_mul_of_nonpos_left (log_le_log he hl) (neg_nonpos.mpr hp)

theorem fibre_interval (X : Ω → A) (w : Ω) :
    P.weight w ≤ ∑' v, fibreTerm P X w v ∧ (∑' v, fibreTerm P X w v) ≤ 1 := by
  have h := fibre_summable P X w
  refine ⟨?_, (h.tsum_le_tsum (fun v => (fibre_bounds P X w v).2)
    P.total.summable).trans_eq P.total.tsum_eq⟩
  simpa [fibreTerm] using h.le_tsum w (fun v _ => (fibre_bounds P X w v).1)

theorem info_summable (X : Ω → A) : Summable (infoTerm P X) := by
  have hb (w : Ω) := info_bounds (P.nonneg w) (fibre_interval P X w).1 (fibre_interval P X w).2
  exact Summable.of_nonneg_of_le (fun w => (hb w).1) (fun w => (hb w).2) P.finiteH

def kept (s : Finset Ω) := ∑ w ∈ s, P.weight w

def cutoffTerm (X : Ω → A) (s : Finset Ω) (w : Ω) :=
  if w ∈ s then -P.weight w * log ((∑ v ∈ s, fibreTerm P X w v) / kept P s) else 0

def cutoffBill (X : Tap → Ω → B) (s : Finset Ω) : Bill :=
  fun S => ∑' w, cutoffTerm P (observe X S) s w

theorem kept_limit : Tendsto (kept P) atTop (𝓝 1) := P.total

theorem kept_le_one (s : Finset Ω) : kept P s ≤ 1 :=
  (P.total.summable.sum_le_tsum s (fun w _ => P.nonneg w)).trans_eq P.total.tsum_eq

theorem cutoff_bound (X : Ω → A) (s : Finset Ω) (hs : 0 < kept P s) (w : Ω) :
    ‖cutoffTerm P X s w‖ ≤ negMulLog (P.weight w) := by
  rw [cutoffTerm,Real.norm_eq_abs]
  split
  · rename_i hw
    have hl : P.weight w ≤ ∑ v ∈ s, fibreTerm P X w v := by
      simpa [fibreTerm] using single_le_sum
        (f := fibreTerm P X w) (fun v _ => (fibre_bounds P X w v).1) hw
    have hu : (∑ v ∈ s, fibreTerm P X w v) ≤ kept P s :=
      sum_le_sum fun v _ => (fibre_bounds P X w v).2
    have hb := info_bounds (P.nonneg w) ((le_div_iff₀ hs).mpr
      ((mul_le_of_le_one_right (P.nonneg w) (kept_le_one P s)).trans hl))
      ((div_le_one hs).mpr hu)
    exact (abs_of_nonneg hb.1).le.trans hb.2
  · rw [abs_zero]
    exact negMulLog_nonneg (P.nonneg w) ((fibre_interval P X w).1.trans (fibre_interval P X w).2)

theorem cutoff_term_limit (X : Ω → A) (w : Ω) :
    Tendsto (fun s => cutoffTerm P X s w) atTop (𝓝 (infoTerm P X w)) := by
  rcases (P.nonneg w).eq_or_lt with hw | hw
  · simp [cutoffTerm,infoTerm,← hw]
  have hf : Tendsto (fun s : Finset Ω => ∑ v ∈ s, fibreTerm P X w v) atTop
      (𝓝 (∑' v, fibreTerm P X w v)) := (fibre_summable P X w).hasSum
  have h := hf.div (kept_limit P) one_ne_zero
  rw [div_one] at h
  refine ((h.log (hw.trans_le (fibre_interval P X w).1).ne').const_mul (-P.weight w)).congr' ?_
  filter_upwards [eventually_ge_atTop ({w} : Finset Ω)] with s hs
  simp [cutoffTerm,show w ∈ s from hs (mem_singleton_self _)]

theorem cutoff_limit (X : Tap → Ω → B) (S : Finset Tap) :
    Tendsto (fun s => cutoffBill P X s S) atTop (𝓝 (discreteBill P X S)) := by
  apply tendsto_tsum_of_dominated_convergence P.finiteH (cutoff_term_limit P (observe X S))
  filter_upwards [(kept_limit P).eventually (Ioi_mem_nhds zero_lt_one)] with s hs
  exact cutoff_bound P _ s hs

/-- A finite sample space only visits finitely many letters, even if B is infinite. -/
theorem finite_observations {Ψ : Type} [Fintype Ψ] (Q : FiniteLaw Ψ) (X : Tap → Ψ → B) :
    FiniteEntropy (entropyBill Q X) := by
  let R := Set.range (fun p : Tap × Ψ => X p.1 p.2)
  let Y : Tap → Ψ → R := fun i v => ⟨X i v,⟨(i,v),rfl⟩⟩
  refine ⟨Ψ,R,inferInstance,Q,Y,(Set.finite_range _).to_subtype,?_⟩
  funext S
  apply entropy_same
  intro v w
  rw [observe_eq,observe_eq]
  exact ⟨fun h i hi => Subtype.ext (h i hi),fun h i hi => congrArg Subtype.val (h i hi)⟩

def keptLaw (s : Finset Ω) (hs : 0 < kept P s) : FiniteLaw ↥s where
  weight w := P.weight w / kept P s
  nonneg w := div_nonneg (P.nonneg _) hs.le
  total := by
    simp only [div_eq_mul_inv,← sum_mul,sum_coe_sort]
    rw [← div_eq_mul_inv]
    exact div_self hs.ne'

theorem cutoff_scale (X : Tap → Ω → B) (s : Finset Ω) (hs : 0 < kept P s) :
    cutoffBill P X s = fun S => kept P s *
      entropyBill (keptLaw P s hs) (fun i w => X i w.val) S := by
  funext S
  unfold cutoffBill
  rw [tsum_eq_sum (s := s) (by intro w hw; simp [cutoffTerm,hw])]
  simp only [entropyBill,obsH,mul_sum]
  rw [← sum_coe_sort]
  apply sum_congr rfl
  intro w _
  simp only [cutoffTerm,w.property,↓reduceIte]
  have he : atomMass (keptLaw P s hs) (observe (fun i w => X i w.val) S)
      (observe (fun i w => X i w.val) S w) =
      (∑ v ∈ s, fibreTerm P (observe X S) w.val v) / kept P s := by
    rw [atomMass,← sum_coe_sort s,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro v _
    have ho (u : ↥s) : observe (fun i (z : ↥s) => X i z.val) S u = observe X S u.val := rfl
    rw [ho,ho]
    by_cases h : observe X S v.val = observe X S w.val <;>
      simp [fibreTerm,h,keptLaw,div_eq_mul_inv]
  rw [he]
  simp only [keptLaw]
  field_simp

theorem cutoff_poly (X : Tap → Ω → B) (s : Finset Ω) (hs : 0 < kept P s) :
    PolyBill (cutoffBill P X s) := by
  rw [cutoff_scale P X s hs]
  exact weighted_poly (fun _ => entropy_poly)
    (.scale (finite_observations _ _) _ hs.le)

theorem countable_poly {G : Bill} (h : CountableEntropy G) : PolyBill G := by
  obtain ⟨Ω,B,_,_,P,X,rfl⟩ := h
  have hp : ∀ᶠ s in atTop, PolyBill (cutoffBill P X s) := by
    filter_upwards [(kept_limit P).eventually (Ioi_mem_nhds zero_lt_one)] with s hs
    exact cutoff_poly P X s hs
  have ht := cutoff_limit P X
  refine ⟨?_,?_,?_⟩
  · exact tendsto_nhds_unique (ht ∅) (tendsto_const_nhds.congr' (hp.mono fun s h => h.1.symm))
  · intro S T hst
    exact le_of_tendsto_of_tendsto (ht S) (ht T) (hp.mono fun _ h => h.2.1 hst)
  · intro S T
    exact le_of_tendsto_of_tendsto ((ht _).add (ht _)) ((ht S).add (ht T))
      (hp.mono fun _ h => h.2.2 S T)

theorem countable_class : ClassicalClass CountableEntropy :=
  classical_sandwich (fun _ => countable_poly) (Or.inl (fun _ => finite_to_countable))

theorem countable_minima {F : Bill} {Δ : ℝ} (h : DistanceResult F Δ) :
    ExactMinima CountableEntropy F Δ := h.minima _ countable_class

end
end Rise
