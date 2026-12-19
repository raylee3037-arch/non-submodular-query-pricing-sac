import ClassicalPrices
import GateBounds

/-!
Entry points Q and AC3 use the supply, additivity and cone-comparison facts of
the experiment as hypotheses. The two prices being compared are conclusions.
The obstruction applies equally to the explicit eight-entry tariff (table_case).
-/
namespace Rise
noncomputable section
open Tap Real

/-- The full two-order test. The lower bound lo is in the same units as d. -/
structure Result (F : Bill) (a p d lo : ℝ) : Prop where
  nested : small ⊂ large ∧ extra ∉ small ∧ target ∉ small ∧ target ∉ large
  before : fee F small target = p - d
  after : fee F large target = p
  extraFirst : fee F small extra = a - d
  extraLast : fee F (insert target small) extra = a
  total : F (insert target large) = a + p
  change : fee F large target - fee F small target = d
  strict : fee F small target < fee F large target
  lower : lo < d
  defect : slack F = -d
  excluded : ¬ Submodular F
  noFit : ∀ q, Falls q → q ≠ quote F
  miss : ∀ q, Falls q →
    lo / 2 < max |q.early - (quote F).early| |q.late - (quote F).late|

variable {F : Bill} {a p d lo : ℝ}

theorem conclude (h : Inputs F a p d) (hl : 0 ≤ lo) (hd : lo < d) :
    Result F a p d lo := by
  obtain ⟨hpair, hfirst, hlast, ht⟩ := two_orders h
  obtain ⟨hjump, hs, hslack, hno, hm⟩ := obstruction h (hl.trans_lt hd)
  refine ⟨fresh, congrArg Quote.early hpair, congrArg Quote.late hpair, hfirst, hlast,
    ht, hjump, hs, hd, hslack, hno, hm, ?_⟩
  intro q hq
  exact lt_of_lt_of_le (by linarith only [hd]) (uniform_error h q hq)

/-- A stand-alone finite counterexample for every admissible shared cost.
It covers all subsets, not just the two prices used in the contradiction. -/
theorem table_case (hd : 0 < d) (ha : d ≤ a) (hp : d ≤ p) :
    Monotone (tariff a p d) ∧ Result (tariff a p d) a p d 0 :=
  ⟨tariff_mono hd.le ha hp, conclude (tariff_inputs a p d) le_rfl hd⟩

/-- K = ω(X) log 2, with the full sector mass bounded by its angular half-width.
Q1–Q2 give the single-input prices, additivity and two persistent supplies.
The last hypothesis is the two-gate comparison of Q3, in units of s³. -/
theorem Q {β K z : ℝ} (hβ : β = 1/4 ∨ β = 19/64)
    (hk : 0 < K) (hcap : K ≤ (1/16)^3 * log 2)
    (h : Inputs F (K/4) (3*K) z)
    (comparison : (1/16)^3 * qRef β ≤ z) :
    Result F (K/4) (3*K) z (0.0253*K) := by
  apply conclude h (by positivity)
  have hm := mul_lt_mul_of_pos_left (q_ref_bound hβ) (show (0:ℝ) < (1/16)^3 by norm_num)
  linarith only [hcap, comparison, hm]

/-- W3: cost of the bridge after the four W1 contacts, before A₂. -/
def bridge (K : ℝ) :=
  (3 * 2 + 21/8) * K - (3*K/2 + 3*K/2 + 13*K/8 + 13*K/8)
def raisePrice (K : ℝ) := (liftHeight - 3) * K

theorem bridge_price (K : ℝ) : bridge K = 19*K/8 := by
  unfold bridge
  ring

/-- AC3 has A₂ already installed, J as extra, and x̄_A@H as target.
The two copies in Z3 are for the comparison only. -/
theorem AC3 {K δ₂ : ℝ} (hk : 0 < K) (hcap : K ≤ (1/128)^3 * log 2)
    (h : Inputs F (bridge K) (raisePrice K) δ₂)
    (comparison : (1/128)^3 * acRef ≤ 2*δ₂) :
    Result F (19*K/8) (raisePrice K) δ₂ (0.033117*K) := by
  rw [bridge_price] at h
  apply conclude h (by positivity)
  have hm := mul_lt_mul_of_pos_left ac_ref_bound (show (0:ℝ) < (1/128)^3 by norm_num)
  linarith only [hcap, comparison, hm]

/-- A fixed discrete law fails even when the old observation is an arbitrary block. -/
theorem exclude_shannon (h : Result F a p d lo) {Z A X : Type*} (P : Law Z A X)
    (hfin : Summable (fun i : Z × X => coarse P i.1 i.2)) :
    shannon P ≠ quote F :=
  h.noFit _ (shannon_falls P hfin).1

theorem exclude_linear (h : Result F a p d lo)
    {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V] (U B W : Submodule k V)
    [FiniteDimensional k U] [FiniteDimensional k B] [FiniteDimensional k W] (hub : U ≤ B) :
    linear U B W ≠ quote F :=
  h.noFit _ (linear_falls U B W hub)

theorem exclude_rank (h : Result F a p d lo) {ι : Type*} (M : Matroid ι)
    (U B W : Set ι) (hub : U ⊆ B) (hf : M.IsRkFinite (B ∪ W)) :
    rankQuote M U B W ≠ quote F :=
  h.noFit _ (rank_falls M U B W hub hf)

theorem exclude_mixture (h : Result F a p d lo) {ι : Type*}
    (I : Finset ι) (w : ι → ℝ) (q : ι → Quote) (fixed : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hq : ∀ i ∈ I, Falls (q i)) :
    mix I w q fixed ≠ quote F :=
  h.noFit _ (mix_falls I w q fixed hw hq)

/-- The same conclusion for a summable family, including countably many weights. -/
theorem exclude_series (h : Result F a p d lo) {ι : Type*}
    (w : ι → ℝ) (q : ι → Quote) (fixed : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, Falls (q i))
    (he : Summable (fun i => w i * (q i).early))
    (hl : Summable (fun i => w i * (q i).late)) :
    Quote.mk (fixed + ∑' i, w i * (q i).early) (fixed + ∑' i, w i * (q i).late) ≠ quote F :=
  h.noFit _ (add_le_add_right (hl.tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (hq i) (hw i)) he) fixed)

end
end Rise
