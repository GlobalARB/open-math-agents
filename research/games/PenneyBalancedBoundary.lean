import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! Local probabilities for uniformly balanced binary strings on 2n coordinates. -/
open Filter Finset Topology
namespace Penney.BalancedBoundary
noncomputable section

def centralMass (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4^n

theorem centralMass_pos (n : ℕ) : 0 < centralMass n := by
  unfold centralMass
  positivity [Nat.centralBinom_pos n]

theorem centralMass_succ (n : ℕ) :
    centralMass (n+1) * (2*((n:ℝ)+1)) = centralMass n * (2*n+1) := by
  have h : ((n:ℝ)+1) * ((n+1).centralBinom:ℝ) = 2*(2*(n:ℝ)+1)*n.centralBinom :=
    by exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold centralMass
  rw [pow_succ]
  field_simp
  linarith

/-- Revealing the two boundaries of each word leaves at least half its bits
unseen when the boundary width is at most n/4. Conditioning on balance then
costs at most twice the unconditioned probability of a boundary event. -/
theorem centralMass_ratio {m n : ℕ} (hle : m ≤ n) :
    (m:ℝ)*centralMass m ≤ (n:ℝ)*centralMass n := by
  induction n, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have h := centralMass_succ n
    have hp := centralMass_pos n
    push_cast
    apply ih.trans
    nlinarith

theorem middle_remaining {m n : ℕ} (hm : 0 < m) (hle : m ≤ n) (half : n ≤ 2*m) :
    centralMass m ≤ 2*centralMass n := by
  have h := centralMass_ratio hle
  have hh : (n:ℝ) ≤ 2*m := by exact_mod_cast half
  have hr : (0:ℝ)<m := by exact_mod_cast hm
  apply (mul_le_mul_iff_right₀ hr).mp
  nlinarith [mul_le_mul_of_nonneg_right hh (centralMass_pos n).le]

def fallingRatio (k n : ℕ) : ℝ := (n.descFactorial k : ℝ)/(n:ℝ)^k

theorem fallingRatio_limit (k : ℕ) :
    Tendsto (fallingRatio k) atTop (𝓝 1) := by
  induction k with
  | zero =>
    change Tendsto (fun n : ℕ => (n.descFactorial 0:ℝ)/(n:ℝ)^0) _ _
    simp
  | succ k ih =>
    have h₁ := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (k:ℝ)
    have h₂ : Tendsto (fun n : ℕ => 1-(k:ℝ)/n) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=(1:ℝ))).sub h₁
    apply (show Tendsto (fun n => (1-(k:ℝ)/n)*fallingRatio k n) atTop (𝓝 1) by
      simpa using h₂.mul ih).congr'
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
    simp only [fallingRatio,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega : k≤n),pow_succ]
    field_simp

/-- Conditional probability of a prescribed pattern with a ones and b zeros
in a uniformly selected balanced string on 2n coordinates. -/
def localMass (a b n : ℕ) : ℝ :=
  (n.descFactorial a : ℝ)*n.descFactorial b/(2*n).descFactorial (a+b)

theorem localMass_limit (a b : ℕ) :
    Tendsto (localMass a b) atTop (𝓝 ((1/2:ℝ)^(a+b))) := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  have h := ((fallingRatio_limit a).mul (fallingRatio_limit b)).div
    ((fallingRatio_limit (a+b)).comp ht) (by norm_num)
  have hg := h.mul_const ((1/2:ℝ)^(a+b))
  simp only [one_mul,div_one] at hg
  apply hg.congr'
  filter_upwards [eventually_ge_atTop (a+b+1)] with n hn
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  change fallingRatio a n * fallingRatio b n / fallingRatio (a+b) (2*n) * _ = _
  simp only [fallingRatio,localMass,Nat.cast_mul,Nat.cast_ofNat]
  rw [div_pow,one_pow,mul_pow,pow_add (n:ℝ)]
  field_simp
private theorem choose_real {k n : ℕ} (hk : k ≤ n) :
    (n.choose k:ℝ) = n.factorial/((k.factorial:ℝ)*(n-k).factorial) := by
  apply (eq_div_iff (by positivity)).2
  exact_mod_cast (show n.choose k*(k.factorial*(n-k).factorial)=n.factorial by
    simpa [Nat.mul_assoc] using Nat.choose_mul_factorial_mul_factorial hk)

private theorem falling_real {k n : ℕ} (hk : k ≤ n) :
    (n.descFactorial k:ℝ) = n.factorial/(n-k).factorial := by
  apply (eq_div_iff (by positivity)).2
  exact_mod_cast (show n.descFactorial k*(n-k).factorial =n.factorial by
    rw [Nat.mul_comm,Nat.factorial_mul_descFactorial hk])

/-- Number of ways to extend specified bits to exact balance, divided by the
number of balanced strings. The count includes any choices of bit positions. -/
theorem choose_ratio_eq {a b n : ℕ} (ha : a≤n) (hb : b≤n) :
    ((2*n-a-b).choose (n-a):ℝ)/(2*n).choose n = localMass a b n := by
  unfold localMass
  rw [choose_real (show n-a ≤ 2*n-a-b by omega),choose_real (show n ≤ 2*n by omega),
    falling_real ha,falling_real hb,falling_real (show a+b≤2*n by omega)]
  rw [show 2*n-a-b-(n-a) = n-b by omega,show 2*n-n=n by omega,
      show 2*n-a-b=2*n-(a+b) by omega]
  field_simp

theorem boundary_balanced_limit (a b : ℕ) :
    Tendsto (fun n : ℕ => ((2*n-a-b).choose (n-a):ℝ)/(2*n).choose n)
      atTop (𝓝 ((1/2:ℝ)^(a+b))) := by
  apply (localMass_limit a b).congr'
  filter_upwards [eventually_ge_atTop (a+b)] with n hn
  exact (choose_ratio_eq (by omega) (by omega)).symm

/-- Extending two equal-length interiors to equal total word weights has at
most the central binomial number of possibilities, for any boundary weights. -/
theorem interior_bound (m j : ℕ) :
    ((2*m).choose j : ℝ)/(4:ℝ)^m ≤ centralMass m := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_centralBinom j m

/-- Exact maximum conditional inflation factor for events read entirely on the
boundaries, using the pointwise bound for the remaining interior count. -/
theorem relative_interior_bound {m n : ℕ} (hm : 0<m) (hle : m≤n) (half : n≤2*m) (j : ℕ) :
    (((2*m).choose j:ℝ)/(4:ℝ)^m)/centralMass n ≤ 2 := by
  apply (div_le_iff₀ (centralMass_pos n)).2
  exact (interior_bound m j).trans (middle_remaining hm hle half)

/-- Wallis' product gives the normalizing constant for the number of pairs of
equal-weight binary words of length n. -/
private theorem wallisIdentity (n : ℕ) :
    Real.Wallis.W n * (2*(n:ℝ)+1) * (centralMass n)^2 = 1 := by
  induction n with
  | zero => norm_num [Real.Wallis.W,centralMass,Nat.centralBinom]
  | succ n ih =>
    have hs : centralMass (n+1) = centralMass n * (2*n+1)/(2*((n:ℝ)+1)) := by
      apply (eq_div_iff (by positivity)).2
      exact centralMass_succ n
    rw [Real.Wallis.W_succ,hs]
    push_cast
    calc
      _ = Real.Wallis.W n * (2*(n:ℝ)+1) * centralMass n ^ 2 := by field_simp; ring
      _ = 1 := ih

theorem central_limit :
    Tendsto (fun n : ℕ => Real.sqrt n * centralMass n) atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  have h := Stirling.tendsto_self_div_two_mul_self_add_one.div
    Real.Wallis.tendsto_W_nhds_pi_div_two (by positivity)
  have hval : (1/2:ℝ) / (Real.pi/2) = 1/Real.pi := by field_simp
  rw [hval] at h
  have h' := h.sqrt
  rw [Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one] at h'
  apply h'.congr
  intro n
  change Real.sqrt (((n:ℝ)/(2*n+1)) / Real.Wallis.W n) = _
  rw [← Real.sqrt_sq (by exact mul_nonneg (Real.sqrt_nonneg _) (centralMass_pos _).le :
    0 ≤ Real.sqrt n*centralMass n)]
  congr 1
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have he := wallisIdentity n
  field_simp [(Real.Wallis.W_pos n).ne']
  linear_combination -(n:ℝ)*he

end
end Penney.BalancedBoundary
