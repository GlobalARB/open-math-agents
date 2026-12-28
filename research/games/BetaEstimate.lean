import research.games.BetaBarrier
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace BetaGame
noncomputable section
open Real

private theorem exp_pair_lower {x y z : ℝ} (h : 2*z ≤ x+y) :
    exp z ≤ (exp x+exp y)/2 := by
  have h1 : 2 ≤ exp (x-z)+exp (y-z) := by
    linarith [add_one_le_exp (x-z),add_one_le_exp (y-z)]
  rw [exp_sub,exp_sub,← add_div,le_div_iff₀ (exp_pos z)] at h1
  linarith

private theorem log_lower {a b k L : ℝ} (ha : 0<a) (hk : 0≤k)
    (hL : k≤L) (hd : |b-a|≤3*L) (hb : a/2≤b) :
    b-a-k-24*L^2/a ≤ a*log (b/(a+k)) := by
  have hb' : 0<b := by linarith
  have hd' : |b-a-k| ≤ 4*L := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg hk]
    linarith
  have hbound : (b-a)*(b-a-k)≤12*L^2 := by
    have h1 := mul_le_mul hd hd' (abs_nonneg _) (by linarith)
    rw [← abs_mul] at h1
    linarith [(le_abs_self _).trans h1]
  have hlog := Real.one_sub_inv_le_log_of_pos (show 0<b/(a+k) by positivity)
  rw [inv_div] at hlog
  apply le_trans _ (mul_le_mul_of_nonneg_left hlog ha.le)
  field_simp
  linarith [mul_le_mul_of_nonneg_left hbound ha.le,
    mul_le_mul_of_nonneg_right hb (sq_nonneg L)]

/-- Local lower comparison. H and T are separate exponents for the two
continuations. Only the heads denominator changes after observing a head. -/
theorem lower_step {a b L e H T Z : ℝ} {k : ℕ}
    (ha : 0<a) (hL : (k:ℝ)≤L) (hd : |b-a|≤3*L) (hb : a/2≤b)
    (he : 26*L^2≤e*a)
    (hH : H≤2*L^2)
    (ih : exp (H/(2*(a+1))) ≤ ratio k (a+1) b)
    (it : exp (T/(2*a)) ≤ ratio k a (b+1))
    (hz : Z ≤ (H+T)/2 + (b-a-k) - e) :
    exp (Z/(2*a)) ≤ ratio (k+1) a b := by
  have hb' : 0<b := by linarith
  have hsh : H-2*L^2/a ≤ a*H/(a+1) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hH ha.le]
  have he' : 26*L^2/a ≤ e := (div_le_iff₀ ha).mpr he
  have hlog := log_lower ha (Nat.cast_nonneg k) hL hd hb
  rw [ratio]
  apply le_max_of_le_right
  apply le_trans _ (div_le_div_of_nonneg_right (add_le_add ih
    (mul_le_mul_of_nonneg_left it (show 0≤ b/(a+k) by positivity))) (by norm_num))
  have hc := exp_log (show 0 < b/(a+k) by positivity)
  rw [← hc,← exp_add]
  apply exp_pair_lower
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [show a*(2*(Z/(2*a)))=Z by field_simp,
    show a*(H/(2*(a+1))+(log (b/(a+k))+T/(2*a))) =
      (a*H/(a+1))/2 + a*log (b/(a+k)) + T/2 by field_simp; ring]
  rw [mul_div_assoc 2 (L^2)] at hsh
  rw [mul_div_assoc 24 (L^2)] at hlog
  rw [mul_div_assoc 26 (L^2)] at he'
  have hnn : 0≤L^2/a := by positivity
  linarith

/-- The decaying term pays for the boundary error in the linearized recursion. -/
def score (e k : ℝ) (j : ℕ) := k*profile (shift-e) j - 10*(3/4:ℝ)^j

theorem score_step (k : ℝ) (j : ℕ) {e : ℝ} (he : 0≤e) :
    score e (k+1) (j+1) ≤ (score e k j + score e k (j+1+3))/2 +
      (k/2+((j:ℝ)+1)/2-shift+2*e-k)-e := by
  have hh := congrArg (fun z => k*z) (profile_average (shift-e) j)
  have hc : (shift-e)*r^(j+1) ≤ (3/4:ℝ)^(j+1) := by
    have : r^(j+1) ≤ (3/4:ℝ)^(j+1) := by
      have h1 := r_pos; gcongr; exact r_small
    linarith [mul_le_mul_of_nonneg_right (show shift-e ≤ 1 by linarith [shift_small.2])
      (pow_nonneg r_pos.le (j+1))]
  have hz : 0 ≤ (3/4:ℝ)^j := by positivity
  unfold score
  rw [show j+1+3=j+4 by omega,pow_add (3/4:ℝ) j 4,pow_succ (3/4:ℝ) j]
  rw [pow_succ (3/4:ℝ) j] at hc
  have hx : profile (shift-e) (j+1) ≤ ((j:ℝ)+1)/2-(shift-e)+(3/4:ℝ)^j*(3/4) := by
    unfold profile
    rw [Nat.cast_succ]
    linarith
  rw [show j+1+3=j+4 by omega] at hh
  linarith

theorem score_upper {k L e : ℝ} (hk : 0≤k) (hL : k≤L) (he : e≤1/2)
    (j : ℕ) (hj : (j:ℝ) ≤ 3*L) : score e k j ≤ 2*L^2 := by
  have h1 : profile (shift-e) j ≤ (j:ℝ)/2 := by
    unfold profile
    have hh : 0≤shift-e := by linarith [shift_small.1]
    have hx := pow_le_one₀ r_pos.le (show r≤1 by linarith [r_small]) (n:=j)
    linarith [mul_le_mul_of_nonneg_left hx hh]
  unfold score
  have hu := mul_le_mul_of_nonneg_left h1 hk
  have hp : 0 ≤ (3/4:ℝ)^j := by positivity
  nlinarith [mul_le_mul hL hj (Nat.cast_nonneg j) (by linarith)]

end
end BetaGame
