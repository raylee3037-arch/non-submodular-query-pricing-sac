import Marginal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Independent proofs for fixed classical prices. The old observations can be bundled into Z,
the added observations into A, and the queried block into X. Both quotes average over
the very same joint mass. We use natural logs; changing to bits scales both prices.
-/
namespace Rise
noncomputable section

open Real

/-- Contribution of an atom of mass p in a conditioning cell of mass r. -/
def term (p r : ℝ) := p * (log r - log p)

theorem term_nonneg {p r : ℝ} (hp : 0 ≤ p) (hr : p ≤ r) : 0 ≤ term p r := by
  rcases hp.eq_or_lt with h | h
  · simp [term, ← h]
  · exact mul_nonneg hp (sub_nonneg.mpr (Real.log_le_log h hr))

/-- Pointwise log inequality. The correction sums to zero down each column. -/
theorem atom_bound {p r c t : ℝ} (hp : 0 ≤ p) (hr : p ≤ r) (hc : p ≤ c) (ht : c ≤ t) :
    term p r ≤ p * (log t - log c) + r * (c / t) - p := by
  rcases hp.eq_or_lt with h | h
  · have hrc := mul_nonneg (hp.trans hr) (div_nonneg (hp.trans hc) (hp.trans (hc.trans ht)))
    simpa [term, ← h] using hrc
  have hr' := h.trans_le hr
  have hc' := h.trans_le hc
  have ht' := hc'.trans_le ht
  have hlog := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < r * c / (p * t) by positivity)) hp
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hr'.ne' hc'.ne',
      Real.log_mul h.ne' ht'.ne'] at hlog
  have he : p * (r * c / (p * t) - 1) = r * (c / t) - p := by
    field_simp
  rw [he] at hlog
  unfold term
  linarith only [hlog]

variable {Z A X : Type*}

/-- A comparison also showing that the finer series converges. -/
theorem sum_bound {ι : Type*} {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i) (hg : Summable g) :
    Summable f ∧ (∑' i, f i) ≤ ∑' i, g i := by
  have hs := Summable.of_nonneg_of_le hf h hg
  exact ⟨hs, hs.tsum_le_tsum h hg⟩

/-- p is a column (one fixed x), r contains all row masses at one fixed z. -/
theorem column_bound (p r : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, p i ≤ r i)
    (sp : Summable p) (sr : Summable r) :
    Summable (fun i => term (p i) (r i)) ∧
    (∑' i, term (p i) (r i)) ≤ term (∑' i, p i) (∑' i, r i) := by
  let c := ∑' i, p i
  let t := ∑' i, r i
  have hct : c ≤ t := sp.tsum_le_tsum hr sr
  have hc : 0 ≤ c := tsum_nonneg hp
  have hcancel : t * (c / t) = c := by
    by_cases hz : t = 0
    · have hc0 : c = 0 := le_antisymm (hct.trans_eq hz) hc
      rw [hz, hc0, zero_mul]
    · exact mul_div_cancel₀ _ hz
  have h := sum_bound (fun i => term_nonneg (hp i) (hr i))
    (fun i => atom_bound (hp i) (hr i) (sp.le_tsum i (fun j _ => hp j)) hct)
    (((sp.mul_right (log t - log c)).add (sr.mul_right (c / t))).sub sp)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [((sp.mul_right _).add (sr.mul_right _)).tsum_sub sp,
      (sp.mul_right _).tsum_add (sr.mul_right _), sp.tsum_mul_right, sr.tsum_mul_right]
  change c * (log t - log c) + t * (c / t) - c = _
  rw [hcancel, add_sub_cancel_right]
  rfl

/-- The three coordinates have one fixed joint law, allowing countably many atoms. -/
structure Law (Z A X : Type*) where
  mass : Z → A → X → ℝ
  nonneg : ∀ z a x, 0 ≤ mass z a x
  total : HasSum (fun i : Z × A × X => mass i.1 i.2.1 i.2.2) 1

def row (P : Law Z A X) (z : Z) (a : A) := ∑' x, P.mass z a x
def coarse (P : Law Z A X) (z : Z) (x : X) :=
  term (∑' a, P.mass z a x) (∑' a, row P z a)
def fine (P : Law Z A X) (z : Z) (x : X) (a : A) :=
  term (P.mass z a x) (row P z a)

def shannon (P : Law Z A X) : Quote :=
  ⟨∑' z, ∑' x, coarse P z x, ∑' z, ∑' x, ∑' a, fine P z x a⟩

/-- H(X | Z,A) ≤ H(X | Z), including zero-mass cells. Only H(X | Z) must be finite. -/
theorem shannon_falls (P : Law Z A X)
    (hfin : Summable (fun i : Z × X => coarse P i.1 i.2)) :
    Falls (shannon P) ∧ Summable (fun z => ∑' x, ∑' a, fine P z x a) ∧
    (∀ z, Summable (fun x => ∑' a, fine P z x a)) ∧
    ∀ z x, Summable (fine P z x) := by
  have sz (z : Z) : Summable (fun i : A × X => P.mass z i.1 i.2) :=
    P.total.summable.prod_factor z
  have hr (z : Z) (x : X) (a : A) : P.mass z a x ≤ row P z a :=
    ((sz z).prod_factor a).le_tsum x (fun y _ => P.nonneg z a y)
  have hn (z : Z) (x : X) (a : A) : 0 ≤ fine P z x a :=
    term_nonneg (P.nonneg z a x) (hr z x a)
  have hcol (z : Z) (x : X) : Summable (fine P z x) ∧ (∑' a, fine P z x a) ≤ coarse P z x :=
    column_bound (fun a => P.mass z a x) (row P z) (fun a => P.nonneg z a x) (hr z x)
      ((sz z).prod_symm.prod_factor x) (sz z).prod
  have hslice (z : Z) := sum_bound (fun x => tsum_nonneg (hn z x))
    (fun x => (hcol z x).2) (hfin.prod_factor z)
  have h := sum_bound (fun z => tsum_nonneg (fun x => tsum_nonneg (hn z x)))
    (fun z => (hslice z).2) hfin.prod
  exact ⟨h.2, h.1, fun z => (hslice z).1, fun z x => (hcol z x).1⟩

theorem finite_shannon_falls [Finite Z] [Finite X] (P : Law Z A X) : Falls (shannon P) :=
  (shannon_falls P Summable.of_finite).1

theorem rank_difference {u b uw bw : ℕ} (h : bw + u ≤ uw + b) :
    (bw : ℝ) - b ≤ (uw : ℝ) - u := by
  have h' : (bw : ℝ) + u ≤ (uw : ℝ) + b := by exact_mod_cast h
  linarith only [h']

section Linear
variable {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]
open Module

def linear (U B W : Submodule k V) : Quote :=
  ⟨(finrank k ↥(U ⊔ W) : ℝ) - finrank k U, (finrank k ↥(B ⊔ W) : ℝ) - finrank k B⟩

/-- U and B are the two nested spans of old inputs. W can be a whole block. -/
theorem linear_falls (U B W : Submodule k V) [FiniteDimensional k U]
    [FiniteDimensional k B] [FiniteDimensional k W] (h : U ≤ B) : Falls (linear U B W) := by
  have mono := Submodule.finrank_mono (inf_le_inf_right W h)
  have hU := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hB := Submodule.finrank_sup_add_finrank_inf_eq B W
  have hnat : finrank k ↥(B ⊔ W) + finrank k U ≤ finrank k ↥(U ⊔ W) + finrank k B := by
    omega
  unfold Falls linear
  dsimp
  exact rank_difference hnat
end Linear

/-- Matroid rank, only assuming finite rank on the sets actually compared. -/
def rankQuote {ι : Type*} (M : Matroid ι) (U B W : Set ι) : Quote :=
  ⟨((M.eRk (U ∪ W)).toNat : ℝ) - (M.eRk U).toNat,
   ((M.eRk (B ∪ W)).toNat : ℝ) - (M.eRk B).toNat⟩

theorem rank_falls {ι : Type*} (M : Matroid ι) (U B W : Set ι)
    (h : U ⊆ B) (hf : M.IsRkFinite (B ∪ W)) : Falls (rankQuote M U B W) := by
  have hi : U ⊆ B ∩ (U ∪ W) := Set.subset_inter h Set.subset_union_left
  have he := (add_le_add_left (M.eRk_mono hi) (M.eRk (B ∪ (U ∪ W)))).trans
    (M.eRk_submod B (U ∪ W))
  rw [← Set.union_assoc, Set.union_eq_self_of_subset_right h] at he
  have hb : M.eRk B ≠ ⊤ := Matroid.eRk_ne_top_iff.mpr (hf.subset Set.subset_union_left)
  have hu : M.eRk U ≠ ⊤ := Matroid.eRk_ne_top_iff.mpr (hf.subset (h.trans Set.subset_union_left))
  have hw : M.eRk (U ∪ W) ≠ ⊤ := Matroid.eRk_ne_top_iff.mpr (hf.subset (Set.union_subset_union h (Set.Subset.refl W)))
  have hn := ENat.toNat_le_toNat he (by simp [ENat.add_eq_top, hb, hw])
  rw [ENat.toNat_add hu (Matroid.eRk_ne_top_iff.mpr hf), ENat.toNat_add hb hw,
      add_comm, add_comm (M.eRk B).toNat] at hn
  unfold Falls rankQuote
  dsimp
  exact rank_difference hn

end
end Rise
