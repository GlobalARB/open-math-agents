import research.games.BetaBarrier

namespace BetaGame
noncomputable section
open Real

private theorem exp_quad (z : ℝ) (hz : |z| ≤ 1) : exp z ≤ 1+z+z^2 := by
  linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le hz)).2]

private theorem exp_est {t u v : ℝ} (ht : 0≤t) (ht' : t≤1/4)
    (hu : -(t/4)≤u) (hu' : u≤0)
    (hv : 0≤v) (hv' : v≤3*t/4) :
    exp u + exp v ≤ 2+(u+v)+t^2 ∧ exp v ≤ 1+t ∧ 1≤exp v := by
  have au := exp_quad u (abs_le.mpr ⟨by linarith,by linarith⟩)
  have av := exp_quad v (abs_le.mpr ⟨by linarith,by linarith⟩)
  have usq : u^2 ≤ (t/4)^2 := by nlinarith
  have vsq : v^2 ≤ (3*t/4)^2 := by nlinarith
  exact ⟨by nlinarith, by nlinarith [mul_le_mul_of_nonneg_left ht' ht],one_le_exp hv⟩

private theorem ratio_error {a b k z : ℝ} (ha : 0<a) (hk : 0≤k)
    (hz : 1≤z) (hz' : z ≤ 1+k/a) :
    (b/(a+k)-1)*z ≤ (max (b-a) 0-k)/a + (k/a)^2 := by
  by_cases h : 0 ≤ b-(a+k)
  · rw [max_eq_left (show 0≤b-a by linarith)]
    have h1 : 0 ≤ b/(a+k)-1 := sub_nonneg.mpr ((one_le_div (by positivity)).mpr (by linarith))
    calc
      _ ≤ (b/(a+k)-1)*(1+k/a) := mul_le_mul_of_nonneg_left hz' h1
      _ = (b-a-k)/a := by field_simp; ring
      _ ≤ _ := le_add_of_nonneg_right (sq_nonneg _)
  have h1 : b/(a+k)-1 ≤ 0 := sub_nonpos.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hm : 0≤max (b-a) 0 := le_max_right _ _
  calc
    _ ≤ (b/(a+k)-1)*1 := mul_le_mul_of_nonpos_left hz h1
    _ ≤ (max (b-a) 0-k)/(a+k) := by
      rw [mul_one,div_sub_one (by positivity : a+k≠0)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [le_max_left (b-a) 0]
    _ ≤ _ := by
      field_simp
      nlinarith [mul_nonneg (mul_nonneg ha.le hk) hm,show 0≤k^3 by positivity]

theorem local_estimate {a b k η : ℝ} (ha : 0<a) (hk : 0≤k) (hsmall : 4*k≤a)
    (hη : 0≤η) (hη' : η≤1/4) (hkη : k*η≤1/4) (hs : 8*k≤a ∨ η=0)
    (j : ℕ) (hy : b-a-k/2+2*k^2/a ≤ (j:ℝ)/2-(shift-η)) :
    (exp (k / (2*a)*profile (shift-η) (j-1)) +
       b/(a+k)*exp (k / (2*a)*profile (shift-η) (j+3)))/2 ≤
    exp ((k+1)/(2*a)*profile (shift-η) j) := by
  let t := k/a
  let M := t/2*profile (shift-η) j
  let u := t/2*(profile (shift-η) (j-1)-profile (shift-η) j)
  let v := t/2*(profile (shift-η) (j+3)-profile (shift-η) j)
  have ht : 0≤t := by unfold t; positivity
  have ht' : t≤1/4 := (div_le_iff₀ ha).mpr (by linarith)
  obtain ⟨h1,h2,h3,h4,h5⟩ := increments hη hη' j
  have hu : -(t/4)≤u := by unfold u; nlinarith [mul_le_mul_of_nonneg_left h1 ht]
  have hu' : u≤0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
  have hv : 0≤v := mul_nonneg (by positivity) h3
  have hv' : v≤3*t/4 := by unfold v; nlinarith [mul_le_mul_of_nonneg_left h4 ht]
  let δ := if j=0 then η else 0
  have huv : u+v≤t/2*(1+δ) := by
    unfold u v δ
    nlinarith [mul_le_mul_of_nonneg_left h5 ht]
  obtain ⟨he,he',he''⟩ := exp_est ht ht' hu hu' hv hv'
  have hec := ratio_error (a:=a) (b:=b) (k:=k) ha hk he'' he'
  have hm : max (b-a) 0-k/2+2*k^2/a + k*δ/2 ≤ profile (shift-η) j := by
    rcases le_total 0 (b-a) with h|h
    · rw [max_eq_left h]
      by_cases hj : j=0
      · subst j
        simp only [δ,if_pos rfl,profile_zero]
        rw [Nat.cast_zero] at hy
        linarith [shift_small.1]
      have hδ : δ=0 := if_neg hj
      unfold profile
      rw [hδ]
      linarith [mul_nonneg (show 0≤shift-η by linarith [shift_small.1]) (pow_nonneg r_pos.le j)]
    · rw [max_eq_right h]
      apply le_trans _ (profile_nn hη hη' j)
      rcases hs with hs|hs
      · have h2 : 2*k^2/a ≤ k/4 := (div_le_iff₀ ha).mpr
          (by nlinarith [mul_le_mul_of_nonneg_left hs hk])
        have hδ : δ≤1/4 := by unfold δ; split <;> linarith
        nlinarith [mul_le_mul_of_nonneg_left hδ hk]
      have hδ : δ=0 := by simp [δ,hs]
      have h2 : 2*k^2/a ≤ k/2 := (div_le_iff₀ ha).mpr
        (by nlinarith [mul_le_mul_of_nonneg_left hsmall hk])
      rw [hδ]
      linarith
  have hav : (exp u+b/(a+k)*exp v)/2 ≤ exp (profile (shift-η) j/(2*a)) := by
    have hf := div_le_div_of_nonneg_right hm ha.le
    rw [show (max (b-a) 0-k/2+2*k^2/a+k*δ/2)/a =
      (max (b-a) 0-k)/a + k/a/2*(1+δ)+2*(k/a)^2 by ring] at hf
    unfold t at he huv
    linarith [add_one_le_exp (profile (shift-η) j/(2*a)),show profile (shift-η) j/(2*a)=profile (shift-η) j/a/2 by ring]
  rw [show k/(2*a)*profile (shift-η) (j-1)=M+u by unfold M t u; ring,
      show k/(2*a)*profile (shift-η) (j+3)=M+v by unfold M t v; ring,
      show (k+1)/(2*a)*profile (shift-η) j=M+profile (shift-η) j/(2*a) by unfold M t; ring,
      exp_add,exp_add,exp_add]
  linarith [mul_le_mul_of_nonneg_left hav (exp_pos M).le]

theorem ratio_profile_upper (n : ℕ) {a b η : ℝ} (ha : 0<a) (hb : 0<b)
    (hn : 4*((n:ℝ)-1)≤a) (hη : 0≤η) (hη' : η≤1/4) (hkη : n*η≤1/4)
    (hsmall : 8*((n:ℝ)-1)≤a ∨ η=0) (j : ℕ)
    (h : b-a-((n:ℝ)-1)/2+2*(n:ℝ)^2/a ≤ (j:ℝ)/2-(shift-η)) :
    ratio n a b ≤ exp ((n:ℝ)/(2*a)*profile (shift-η) j) := by
  induction n generalizing a b j with
  | zero => simp [ratio]
  | succ n ih =>
    push_cast at hn h hkη hsmall ⊢
    have hk : (n:ℝ)*η≤1/4 := by nlinarith
    have hsa : 8*(n:ℝ)≤a ∨ η=0 := by simpa using hsmall
    have hs : 2*(n:ℝ)^2/a ≤ 2*((n:ℝ)+1)^2/a := by gcongr; linarith
    have hh : 2*(n:ℝ)^2/(a+1) ≤ 2*(n:ℝ)^2/a := by gcongr; linarith
    have hj : (j:ℝ) ≤ ((j-1:ℕ):ℝ)+1 := by exact_mod_cast (show j≤j-1+1 by omega)
    have h1 := ih (show 0<a+1 by positivity) hb (by linarith) hk (hsa.imp_left (by intro h; linarith)) (j-1) (by linarith)
    have h2 := ih ha (show 0<b+1 by positivity) (by linarith) hk (hsa.imp_left (by intro h; linarith)) (j+3) (by push_cast; linarith)
    have h1' : ratio n (a+1) b ≤ exp ((n:ℝ)/(2*a)*profile (shift-η) (j-1)) := by
      apply h1.trans
      rw [exp_le_exp]
      exact mul_le_mul_of_nonneg_right (by gcongr; linarith) (profile_nn hη hη' _)
    rw [ratio]
    apply max_le (one_le_exp (mul_nonneg (by positivity) (profile_nn hη hη' _)))
    refine le_trans ?_ (local_estimate (b:=b) (k:=n) ha (by positivity) (by linarith) hη hη' hk hsa j (by linarith))
    exact div_le_div_of_nonneg_right (add_le_add h1'
        (mul_le_mul_of_nonneg_left h2 (by positivity))) (by norm_num)

theorem bet_sharp (n : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hn : 4*((n:ℝ)-1) ≤ a)
    (h : b-a ≤ ((n:ℝ)-1)/2 - shift - 2*(n:ℝ)^2/a) : ratio n a b = 1 := by
  have hp := ratio_profile_upper n (η:=0) ha hb hn le_rfl (by norm_num) (by simp)
    (Or.inr rfl) 0 (by push_cast; linarith)
  rw [profile_zero,mul_zero,exp_zero] at hp
  exact hp.antisymm (ratio_ge_one n a b)

theorem bet_below (n : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hn : 4*((n:ℝ)-1) ≤ a)
    (h : b-a ≤ ((n:ℝ)-1)/2 - 1 - 2*(n:ℝ)^2/a) : ratio n a b = 1 :=
  bet_sharp n ha hb hn (by linarith [shift_small.2])

private theorem heads_upper (n : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    heads n a b ≤ exp (((n:ℝ)*(a-b)+n*(n-1:ℝ)/2)/(2*b)) := by
  induction n generalizing a with
  | zero => simp [heads]
  | succ n ih =>
    have h1 : 2*a/(a+b) ≤ exp ((a-b)/(2*b)) := by
      apply le_trans _ (add_one_le_exp _)
      field_simp
      nlinarith [sq_nonneg (a-b)]
    have hh := mul_le_mul h1 (ih (show 0 < a+1 by positivity))
      (heads_pos n (show 0<a+1 by positivity) hb).le (exp_pos _).le
    rw [← exp_add] at hh
    rw [heads]
    push_cast
    rw [show (((n:ℝ)+1)*(a-b)+(n+1)*((n:ℝ)+1-1)/2)/(2*b) =
      (a-b)/(2*b)+((n:ℝ)*(a+1-b)+n*(n-1:ℝ)/2)/(2*b) by ring]
    exact hh

theorem wait_above (n : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b) (hn : 0<n)
    (h : ((n:ℝ)-1)/2 < b-a) : 1 < ratio n a b := by
  have he : heads n a b < 1 := by
    apply lt_of_le_of_lt (heads_upper n ha hb)
    rw [exp_lt_one_iff]
    apply div_neg_of_neg_of_pos _ (by positivity)
    nlinarith [mul_lt_mul_of_pos_left h (show 0<(n:ℝ) by positivity)]
  have hv := value_ge_one n ha hb
  unfold value at hv
  by_contra! h'
  linarith [mul_le_mul_of_nonneg_left h' (heads_pos n ha hb).le]

#print axioms bet_below
#print axioms wait_above
end
end BetaGame
