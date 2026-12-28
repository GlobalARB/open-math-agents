import research.games.BetaEstimate

namespace BetaGame
noncomputable section
open Real

/-- In the lattice shifted by 2e, the perturbed profile gives a lower
comparison. The parameter L bounds the original horizon throughout induction. -/
private theorem score_lower (n : ℕ) {a b L e : ℝ} (ha : 0<a)
    (_hL : 1≤L) (hlarge : 6*L≤a) (he0 : 0≤e) (he1 : e≤1/2)
    (he : 26*L^2≤e*a) (j : ℕ) (hj : (j:ℝ) + 3*n ≤ 3*L)
    (h : b-a = ((n:ℝ)-1)/2+(j:ℝ)/2-shift+2*e) :
    exp (score e n j/(2*a)) ≤ ratio n a b := by
  induction n generalizing a b j with
  | zero =>
    rw [ratio,exp_le_one_iff]
    unfold score
    simp only [Nat.cast_zero,zero_mul,zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) (by positivity)
  | succ n ih =>
    push_cast at h hj ⊢
    cases j with
    | zero =>
      apply le_trans _ (ratio_ge_one _ _ _)
      rw [exp_le_one_iff]
      unfold score
      rw [profile_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    | succ j =>
      push_cast at h hj
      have hL' : (n:ℝ)≤L := by linarith [Nat.cast_nonneg (α:=ℝ) j]
      have hj' : (j:ℝ)≤3*L := by linarith [Nat.cast_nonneg (α:=ℝ) n]
      have hd : |b-a| ≤ 3*L := by
        rw [abs_le]
        constructor <;> linarith [shift_small.1,shift_small.2,Nat.cast_nonneg (α:=ℝ) j,
          Nat.cast_nonneg (α:=ℝ) n]
      have hb : a/2≤b := by linarith [(abs_le.mp hd).1]
      have ihh := ih (b:=b) (show 0<a+1 by positivity) (by linarith) (by nlinarith)
        j (by linarith) (by linarith)
      have iht := ih (b:=b+1) ha hlarge he (j+1+3)
        (by push_cast; linarith) (by push_cast; linarith)
      refine lower_step ha hL' hd hb he (score_upper (Nat.cast_nonneg _) hL' he1 j hj')
        ihh iht ?_
      rw [h,add_sub_cancel_right]
      exact score_step n j he0

private theorem positive_gain (k : ℝ) (hk : 0≤k) {e : ℝ} (he : 0≤e) (h : 16 ≤ k*e) :
    0 < (0+score e k 3)/2 + (k/2-shift+2*e-k)-e := by
  have ht : r^3 ≤ (3/4:ℝ)^3 := by
    have h1 := r_pos; gcongr; exact r_small
  have hs : 1 + e/2 ≤ profile (shift-e) 3 := by
    unfold profile
    norm_num
    nlinarith [shift_spec,mul_le_mul_of_nonneg_right ht he]
  unfold score
  nlinarith [mul_le_mul_of_nonneg_left hs hk,shift_small.2]

theorem wait_sharp (k : ℕ) {a b e : ℝ} (ha : 0<a) (hlarge : 6*((k:ℝ)+1)≤a)
    (he0 : 0≤e) (he1 : e≤1/2) (he : 26*((k:ℝ)+1)^2≤e*a) (hk : 16 ≤ k*e)
    (h : b-a = (k:ℝ)/2-shift+2*e) : 1 < ratio (k+1) a b := by
  let L := (k:ℝ)+1
  have hL : 1≤L := by unfold L; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hd : |b-a| ≤ 3*L := by
    rw [abs_le]
    unfold L
    constructor <;> linarith [shift_small.1,shift_small.2,Nat.cast_nonneg (α:=ℝ) k]
  have hb : a/2≤b := by unfold L at hd; linarith [(abs_le.mp hd).1]
  have ihh : exp (0/(2*(a+1))) ≤ ratio k (a+1) b := by
    rw [zero_div,exp_zero]
    exact ratio_ge_one _ _ _
  have iht := score_lower k (b:=b+1) ha hL hlarge he0 he1 he 3
    (by unfold L; push_cast; linarith) (by push_cast; linarith)
  have hh := lower_step ha (show (k:ℝ) ≤ L by unfold L; linarith) hd hb he
    (show 0≤2*L^2 by positivity) ihh iht le_rfl
  apply lt_of_lt_of_le _ hh
  rw [one_lt_exp_iff]
  apply div_pos _ (by positivity)
  rw [h]
  exact positive_gain k (Nat.cast_nonneg _) he0 hk

#print axioms wait_sharp
end
end BetaGame
