import Transfer

/-! A finite grid. Consecutive rows differ by δ(B-x), bounded by 3δ.
Outside its own patch a row entry is dominated by the preceding row's neighbour. -/
namespace Rise
noncomputable section
open Real

structure Mesh (s η ρ κ M : ℝ) where
  N : ℕ
  n : ℕ
  D : ℝ
  δ : ℝ
  pos : 0 < D
  step : 0 < δ
  width : (N:ℝ)*D = spanS s
  rise : (n:ℝ)*δ = M
  two : 2*D ≤ spanS s
  thin : D ≤ η*ρ
  tiny : 3*δ ≤ κ*D^2
  radius : ρ ≤ s^2
  eta : 0 < η
  small : η ≤ 1/1024
  close : ρ ≤ η/16

variable {s η ρ κ M : ℝ}

theorem mesh_exists (hs : Narrow s) (hp : 0 < η) (hb : η ≤ 1/1024) (hr : 0 < ρ)
    (hl : ρ ≤ s^2) (hu : ρ ≤ η/16) (hk : 0 < κ) (hm : 0 < M) :
    Nonempty (Mesh s η ρ κ M) := by
  have hw := (span_bounds hs).1
  obtain ⟨N,hN⟩ := exists_nat_gt (max (spanS s/(η*ρ)) 2)
  have h₁ := (lt_of_le_of_lt (le_max_right _ _) hN)
  have hn : 0 < (N:ℝ) := by linarith
  let D := spanS s/(N:ℝ)
  have hd : 0 < D := div_pos hw hn
  have hdw : (N:ℝ)*D = spanS s := mul_div_cancel₀ _ hn.ne'
  have hde : D ≤ η*ρ := by
    rw [show D = spanS s/(N:ℝ) from rfl, div_le_iff₀ hn]
    linarith only [(div_lt_iff₀ (mul_pos hp hr)).mp (lt_of_le_of_lt (le_max_left _ _) hN)]
  have hk' : 0 < κ*D^2 := by positivity
  obtain ⟨n,h⟩ := exists_nat_gt (3*M/(κ*D^2))
  have hv : 0 < (n:ℝ) := lt_trans (by positivity) h
  have hv' : 3*(M/(n:ℝ)) ≤ κ*D^2 := by
    rw [← mul_div_assoc, div_le_iff₀ hv]
    linarith only [(div_lt_iff₀ hk').mp h]
  exact ⟨⟨N,n,D,M/n,hd,div_pos hm hv,hdw,mul_div_cancel₀ _ hv.ne',
    by linarith only [hdw,mul_le_mul_of_nonneg_right h₁.le hd.le],hde,hv',hl,hp,hb,hu⟩⟩

variable (A : Mesh s η ρ κ M)

def Mesh.node (A : Mesh s η ρ κ M) (i : ℕ) := (i:ℝ)*A.D
def Mesh.mid (A : Mesh s η ρ κ M) (i : ℕ) :=
  max A.D (min (spanS s-A.D) (A.node i))

theorem node_in {i : ℕ} (hi : i ≤ A.N) : inside s (A.node i) := by
  have h : (i:ℝ) ≤ (A.N:ℝ) := by exact_mod_cast hi
  exact ⟨mul_nonneg (Nat.cast_nonneg _) A.pos.le,
    (mul_le_mul_of_nonneg_right h A.pos.le).trans_eq A.width⟩

theorem mid_ok (i : ℕ) : A.D ≤ A.mid i ∧ A.mid i + A.D ≤ spanS s := by
  refine ⟨le_max_left _ _, ?_⟩
  rw [← le_sub_iff_add_le, Mesh.mid]
  exact max_le (by linarith [A.two]) (min_le_left _ _)

theorem mid_region (i : ℕ) (x : ℝ) (hx : inside s x)
    (h : ¬band (A.mid i) A.D x) :
    x < A.node i - A.D ∨ A.node i + A.D < x := by
  by_contra! he
  have hl := hx.1
  have hu := hx.2
  apply h
  rw [band,Mesh.mid]
  constructor
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith) ((min_le_right _ _).trans (by linarith [he.1]))
  · rw [← sub_le_iff_le_add]
    exact le_trans (le_min (by linarith) (by linarith [he.2])) (le_max_right _ _)

def tile (i : ℕ) : Patch s :=
  ⟨A.mid i,A.D,ρ,A.pos,(mid_ok A i).1,(mid_ok A i).2,by
    have hr : 0 < ρ := pos_of_mul_pos_right (A.pos.trans_le A.thin) A.eta.le
    linarith only [A.thin,mul_le_mul_of_nonneg_right A.small hr.le,hr],A.radius⟩

theorem tile_fine (i : ℕ) : Fine (tile A i) η :=
  ⟨A.eta,A.small,A.close,A.thin⟩

def ramp (B : ℝ) (g : Beam) (m κ x : ℝ) : Beam :=
  ⟨g.base-m*B-κ*x^2,g.slope+m+2*κ*x⟩

theorem ramp_eval (B : ℝ) (g : Beam) (r k x y : ℝ) :
    ramp B g r k x y = g y - r*(B-y) + k*(2*x*y-x^2) := by
  simp only [ramp, Beam.eval]
  ring

variable (d : Way) (g : Beam)

def stroke (j i : ℕ) := ramp (edgeB s d) g (M-j*A.δ) κ (A.node i)
def rowList (j : ℕ) := (List.range (A.N+1)).map (stroke A d g j)

theorem in_row {j i : ℕ} (hi : i ≤ A.N) : stroke A d g j i ∈ rowList A d g j :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩

theorem row_rise (hs : Narrow s) (j i : ℕ) {x : ℝ} (hx : inside s x) :
    stroke A d g (j+1) i x - 3*A.δ ≤ stroke A d g j i x := by
  simp only [stroke,ramp_eval,Nat.cast_add,Nat.cast_one]
  have hb : edgeB s d - x ≤ 3 := by linarith [hx.1,(edge_bounds hs d).2.1]
  linarith only [mul_le_mul_of_nonneg_left hb A.step.le]

theorem neighbour_right (hk : 0 < κ) (j i : ℕ) {x : ℝ} (hx : A.node i + A.D < x) :
    stroke A d g j i x + 3*A.δ ≤ stroke A d g j (i+1) x := by
  have he : A.node (i+1) = A.node i + A.D := by simp [Mesh.node,add_mul]
  simp only [stroke, ramp_eval, he]
  linarith only [A.tiny,mul_lt_mul_of_pos_left hx (mul_pos hk A.pos)]

theorem neighbour_left (hk : 0 < κ) (j i : ℕ) {x : ℝ} (hx : x < A.node (i+1) - A.D) :
    stroke A d g j (i+1) x + 3*A.δ ≤ stroke A d g j i x := by
  have he : A.node (i+1) = A.node i + A.D := by simp [Mesh.node,add_mul]
  rw [he] at hx
  simp only [stroke, ramp_eval, he]
  linarith only [A.tiny,mul_lt_mul_of_pos_left hx (mul_pos hk A.pos)]

theorem row_covers (hs : Narrow s) (hk : 0 < κ) (j : ℕ) {i : ℕ} (hi : i ≤ A.N)
    {L : List Beam} (hL : ∀ f ∈ rowList A d g j, f ∈ L) :
    WithinPatch (tile A i) L (stroke A d g (j+1) i) (3*A.δ) := by
  refine ⟨fun x hx => ⟨_, hL _ (in_row A d g hi),row_rise A d g hs j i hx⟩, ?_⟩
  intro x hx hout
  have h := row_rise A d g hs j i hx
  rcases mid_region A i x hx hout with hl|hr
  · cases i with
    | zero =>
      simp only [Mesh.node,Nat.cast_zero,zero_mul] at hl
      linarith [A.pos,hx.1]
    | succ i =>
      exact ⟨_,hL _ (in_row A d g (Nat.le_of_succ_le hi)),
        by linarith only [h,neighbour_left A d g hk j i hl]⟩
  · have hnext : i+1 ≤ A.N := by
      by_contra hbad
      have he : i = A.N := by omega
      rw [he,Mesh.node,A.width] at hr
      linarith [A.pos,hx.2]
    exact ⟨_,hL _ (in_row A d g hnext),by linarith only [h,neighbour_right A d g hk j i hr]⟩

end
end Rise
