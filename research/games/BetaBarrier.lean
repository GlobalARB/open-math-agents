import research.games.BetaCutoff

/-!
# Barriers for the first-bet cutoff

Write j/2 = b−a−(n−1)/2 + A. A heads update sends j to j−1, a tails
update sends it to j+3. Away from the origin a function with average
increment 1/2 is j/2−A+A*r^j, where 1+r^4=2*r.
The value required at the origin is zero, and the continuation value at
j=3 must be one. These two conditions select A = 1/(2(1-r^3)).
-/
namespace BetaGame
noncomputable section
open Real

private theorem exists_root :
    ∃ r : ℝ, r ∈ Set.Icc 0.5436890 0.5436891 ∧ r^3+r^2+r = 1 := by
  have hh : Continuous (fun r : ℝ => r^3+r^2+r) :=
    (((continuous_id.pow 3).add (continuous_id.pow 2)).add continuous_id)
  exact intermediate_value_Icc (show (0.5436890:ℝ) ≤ 0.5436891 by norm_num)
    hh.continuousOn (show (1:ℝ) ∈ Set.Icc (0.5436890^3+0.5436890^2+0.5436890)
      (0.5436891^3+0.5436891^2+0.5436891) by constructor <;> norm_num)

def r : ℝ := exists_root.choose
theorem r_spec : r ∈ Set.Icc 0.5436890 0.5436891 ∧ r^3+r^2+r = 1 :=
  exists_root.choose_spec

theorem r_pos : 0<r := by linarith [r_spec.1.1]
theorem r_small : r≤3/4 := by linarith [r_spec.1.2]

theorem r_step : 1+r^4=2*r := by
  nlinarith [r_spec.2,congrArg (fun z : ℝ => r*z) r_spec.2]

def shift : ℝ := 1/(2*(1-r^3))

theorem shift_approx : 1.095743 ≤ 1/2+shift ∧ 1/2+shift ≤ 1.095745 := by
  have hl : (0.5436890:ℝ)^3 ≤ r^3 := by gcongr; exact r_spec.1.1
  have h1 := r_pos
  have hu : r^3 ≤ (0.5436891:ℝ)^3 := by gcongr; exact r_spec.1.2
  unfold shift
  have hd : 0<2*(1-r^3) := by linarith
  constructor
  · rw [← sub_le_iff_le_add',le_div_iff₀ hd]
    linarith
  rw [← le_sub_iff_add_le',div_le_iff₀ hd]
  linarith

theorem shift_small : 1/2≤shift ∧ shift≤1 := by
  constructor <;> linarith [shift_approx.1,shift_approx.2]

theorem shift_spec : shift*(1-r^3)=1/2 := by
  have h1 := r_pos
  have hu : r^3 ≤ (3/4:ℝ)^3 := by gcongr; exact r_small
  have h0 : 1-r^3 ≠ 0 := by linarith
  unfold shift
  field_simp

def profile (D : ℝ) (j : ℕ) := (j:ℝ)/2 - D + D*r^j

@[simp] theorem profile_zero (D : ℝ) : profile D 0 = 0 := by simp [profile]

theorem profile_three : profile shift 3 = 1 := by
  unfold profile
  norm_num
  linarith [shift_spec]

variable {η : ℝ}

theorem profile_bounds (hη : 0≤η) (hη' : η≤1/4) (j : ℕ) :
    0 ≤ profile (shift-η) (j+1) - profile (shift-η) j ∧
    profile (shift-η) (j+1) - profile (shift-η) j ≤ 1/2 := by
  have hp : 0≤(shift-η)*(1-r) := mul_nonneg (by linarith [shift_small.1]) (by linarith [r_small])
  have hb : (shift-η)*(1-r)≤1/2 := by
    have hh := pow_le_pow_of_le_one r_pos.le (show r≤1 by linarith [r_small])
      (show (1:ℕ)≤3 by decide)
    rw [pow_one] at hh
    have h1 := mul_nonneg hη (show 0≤1-r by linarith [r_small])
    nlinarith [shift_spec,mul_le_mul_of_nonneg_left hh (show 0≤shift by linarith [shift_small.1])]
  have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ r_pos.le (show r≤1 by linarith [r_small])
    (n:=j)) hp
  have h2 := mul_nonneg hp (pow_nonneg r_pos.le j)
  unfold profile
  rw [pow_succ,Nat.cast_succ]
  constructor <;> linarith

theorem profile_nn (hη : 0≤η) (hη' : η≤1/4) (j : ℕ) : 0 ≤ profile (shift-η) j := by
  induction j with
  | zero => simp
  | succ j ih => linarith [(profile_bounds hη hη' j).1]

theorem profile_average (D : ℝ) (j : ℕ) :
    profile D j + profile D (j+1+3) = 2*profile D (j+1)+1 := by
  have hh := congrArg (fun x => D*r^j*x) r_step
  unfold profile
  rw [show j+1+3=j+4 by omega,pow_add,pow_succ r j]
  push_cast
  linarith

theorem increments (hη : 0≤η) (hη' : η≤1/4) (j : ℕ) :
    -(1/2) ≤ profile (shift-η) (j-1)-profile (shift-η) j ∧
    profile (shift-η) (j-1)-profile (shift-η) j ≤ 0 ∧
    0 ≤ profile (shift-η) (j+3)-profile (shift-η) j ∧
    profile (shift-η) (j+3)-profile (shift-η) j ≤ 3/2 ∧
    profile (shift-η) (j-1)-profile (shift-η) j + (profile (shift-η) (j+3)-profile (shift-η) j) ≤ 1 + (if j=0 then η else 0) := by
  have hh : -(1/2) ≤ profile (shift-η) (j-1)-profile (shift-η) j ∧
      profile (shift-η) (j-1)-profile (shift-η) j ≤ 0 := by
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.succ_sub_one]
      constructor <;> linarith [(profile_bounds hη hη' j).1,(profile_bounds hη hη' j).2]
  refine ⟨hh.1,hh.2,?_,?_,?_⟩
  · linarith [(profile_bounds hη hη' j).1,(profile_bounds hη hη' (j+1)).1,(profile_bounds hη hη' (j+2)).1]
  · linarith [(profile_bounds hη hη' j).2,(profile_bounds hη hη' (j+1)).2,(profile_bounds hη hη' (j+2)).2]
  cases j with
  | zero =>
    simp only [Nat.zero_sub, profile_zero, sub_zero, zero_add]
    unfold profile
    push_cast
    nlinarith [shift_spec,mul_nonneg hη (pow_nonneg r_pos.le 3)]
  | succ j => rw [Nat.succ_sub_one,if_neg (Nat.succ_ne_zero _)]; linarith [profile_average (shift-η) j]

end
end BetaGame
