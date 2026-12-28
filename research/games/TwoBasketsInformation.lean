import research.games.TwoBasketsUpper

/-!
# Time to learn which basket wins

The uncertainty here is measured by the error probability of a forecast based
only on the observed prefix.  The bounds apply to every legal coin strategy,
with no assumption on how it selects among optimal continuations.
-/

namespace TwoBaskets.Information
noncomputable section
open Finset Real TwoBaskets.Upper
variable {n : ℕ}

def Available (s : ℕ) (f : Draws n → Bool) : Prop :=
  ∀ x y, (∀ j : Fin n, j.val < s → x j=y j) → f x=f y

def decision (z : ℝ) : Bool := decide (0≤z)
def error (P : Policy n) (f : Draws n → Bool) : ℝ :=
  (((univ : Finset (Draws n)).filter (fun x => decision (diff P x) ≠ f x)).card:ℝ)/2^n

theorem sign_decision (z : ℝ) : TwoBaskets.sign (decision z) = chooseSide z := by
  simp [TwoBaskets.sign,decision,chooseSide]

theorem error_nonneg (P : Policy n) (f : Draws n → Bool) : 0 ≤ error P f := by
  unfold error
  positivity

theorem squared_error (P : Policy n) (f : Draws n → Bool) :
    mean (fun x => (winner P x - TwoBaskets.sign (f x))^2) = 4*error P f := by
  have eq (x : Draws n) : (winner P x - TwoBaskets.sign (f x))^2 =
      4 * (if decision (diff P x) ≠ f x then (1:ℝ) else 0) := by
    unfold winner
    rw [← sign_decision]
    cases decision (diff P x) <;> cases f x <;> norm_num [TwoBaskets.sign]
  simp only [eq]
  rw [mean_scale]
  simp only [mean,error,Finset.sum_boole]

def forecast (P : Policy n) (s : ℕ) (x : Draws n) : Bool :=
  decision (partialScore P s x)

theorem forecast_available (P : Policy n) (s : ℕ) : Available s (forecast P s) := by
  intro x y h
  unfold forecast
  apply congrArg decision
  apply sum_congr rfl
  intro i hi
  have hi' := (mem_filter.mp hi).2
  rw [h i hi',P.online x y i (by intro j hj; exact h j (by omega))]

theorem forecast_error_cost (P : Policy n) {s : ℕ} (hs : s < n) (h4 : 4≤s) :
    (s:ℝ)^2 * error P (forecast P s) ≤ 16 * mean (cost P) := by
  have h := mean_mono (predictor_cost P · hs h4)
  rw [mean_scale,mean_scale] at h
  have he := squared_error P (forecast P s)
  simp only [forecast,sign_decision] at he
  unfold predict at h
  rw [he] at h
  linarith

theorem expected_identity (P : Policy n) :
    2*mean (payoff P) =
    (n:ℝ)*(n+1)/2 + (∑ i : Fin n, |deviation i|) +
    center n * mean (fun x => winner P x * walk univ x) - mean (cost P) := by
  have loc (x : Draws n) :
      2*payoff P x = (n:ℝ)*(n+1)/2 + (∑ i : Fin n, |deviation i|) +
        center n * (winner P x * walk univ x) - cost P x := by
    unfold payoff
    rw [diff_identity]
    ring
  rw [← mean_scale]
  simp only [loc]
  rw [mean_sub,mean_add,mean_const,mean_scale]

/-- No oracle is needed. Compute the eventual winner using only the centered
scores already issued. Its error falls quadratically in the observed length. -/
theorem late (P : Policy n) (hp : (3*(n:ℝ)^2+n)/8 ≤ mean (payoff P))
    (r : ℝ) (hr : 2≤r) (hn : r^3=n) {s : ℕ} (h4 : 4≤s) (hs : s<n) :
    Available s (forecast P s) ∧ (s:ℝ)^2 * error P (forecast P s) ≤ 16512*r^4 := by
  refine ⟨forecast_available P s,?_⟩
  let k := ⌈r^2⌉₊
  have hkl : r^2 ≤ (k:ℝ) := Nat.le_ceil _
  have hku : (k:ℝ) < r^2+1 := Nat.ceil_lt_add_one (sq_nonneg r)
  have hk4 : 4≤k := by exact_mod_cast (show (4:ℝ)≤k by nlinarith)
  have hkn : k<n := by
    exact_mod_cast (show (k:ℝ)<n by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg r)])
  have hbound := gap_bound P k hkn hk4
  have hrpos : 0<r := by linarith
  have hm : 0≤center n := by unfold center; positivity
  have hm' : center n ≤ r^3 := by
    unfold center
    have hns : (4:ℝ)<n := by exact_mod_cast (show 4<n by omega)
    linarith
  have h1 : r≤√(k:ℝ) := Real.le_sqrt_of_sq_le hkl
  have h2 : √(k:ℝ) ≤ 2*r := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith
  have hfirst : center n * √(k:ℝ) ≤ 2*r^4 := calc
    _ ≤ r^3*(2*r) := by gcongr
    _ = _ := by ring
  have hsecond : center n * (32*√(mean (cost P))/√(k:ℝ)) ≤ 32*r^2*√(mean (cost P)) := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < √(k:ℝ))]
    calc
      _ ≤ r^3*(32*√(mean (cost P))) := by gcongr
      _ = 32*r^2*√(mean (cost P))*r := by ring
      _ ≤ 32*r^2*√(mean (cost P))*√(k:ℝ) := by gcongr
  have hh : (n:ℝ) ≤ r^4 := by
    rw [← hn]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  have hD : 2*mean (payoff P) = (n:ℝ)*(n+1)/2 + mean (fun x => |diff P x|) := by
    rw [← mean_scale]
    have hcalc (x : Draws n) : 2*payoff P x = (n:ℝ)*(n+1)/2 + |diff P x| := by
      unfold payoff
      ring
    simp only [hcalc]
    rw [mean_add,mean_const]
  apply (forecast_error_cost P hs h4).trans
  have hc : 64*r^2*√(mean (cost P)) ≤ mean (cost P)+1024*r^4 := by
    nlinarith [sq_nonneg (√(mean (cost P))-32*r^2),sq_sqrt (mean_cost_nonneg P)]
  linarith

end
end TwoBaskets.Information

namespace TwoBaskets.Information
noncomputable section
open Finset Real TwoBaskets.Upper
variable {n : ℕ}

def middle (n s k : ℕ) : Finset (Fin n) := univ.filter fun i => s≤ i.val ∧ i.val<k

theorem middle_card (n s k : ℕ) : (middle n s k).card ≤ k := by
  apply le_trans _ (Finset.card_range k).le
  apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
  intro i hi
  exact mem_range.mpr (mem_filter.mp hi).2.2

theorem middle_correlation (P : Policy n) {s : ℕ} (k : ℕ) {f : Draws n → Bool}
    (hf : Available s f) :
    mean (fun x => winner P x * walk (middle n s k) x) ≤ 2*√(error P f*k) := by
  have horth : mean (fun x => TwoBaskets.sign (f x) * walk (middle n s k) x) = 0 := by
    apply orthogonal
    intro i hi x y h
    have hi' := (mem_filter.mp hi).2.1
    rw [hf x y (by intro j hj; exact h j (by omega))]
  have hcs := cs_mean (fun x => winner P x - TwoBaskets.sign (f x)) (walk (middle n s k))
  rw [squared_error] at hcs
  simp only [sub_mul,mean_sub,horth,sub_zero] at hcs
  have hm : mean (fun x => walk (middle n s k) x ^ 2) = ((middle n s k).card:ℝ) :=
    second_moment _
  rw [hm] at hcs
  have h0 := error_nonneg P f
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply hcs.trans
  have hck : ((middle n s k).card:ℝ) ≤ k := by exact_mod_cast middle_card n s k
  nlinarith [mul_le_mul_of_nonneg_left hck h0]

theorem forecast_gain (P : Policy n) {s k : ℕ} (hs : s<n) (hsk : s≤k) (hk : 4≤k)
    {f : Draws n → Bool} (hf : Available s f) :
    2*(mean (payoff P) - (3*(n:ℝ)^2+n)/8) ≤
    n/4 + (n:ℝ)*(√(s:ℝ)+2*√(error P f*k)) + 256*(n:ℝ)^2/k := by
  have he (x : Draws n) : walk univ x =
      walk (issued n s) x + walk (middle n s k) x + walk (tail n k) x := by
    have hj : (univ : Finset (Fin n)) = issued n s ∪ middle n s k ∪ tail n k := by
      ext i
      simp only [issued,middle,tail,mem_filter,mem_union,mem_univ,true_and,true_iff]
      omega
    unfold walk
    rw [hj,sum_union (by
      apply disjoint_left.mpr
      intro i hi hi'
      simp only [issued,middle,tail,mem_filter,mem_union,mem_univ,true_and] at hi hi'
      omega),sum_union (by
      apply disjoint_left.mpr
      intro i hi hi'
      exact (not_lt.mpr (mem_filter.mp hi').2.1) (mem_filter.mp hi).2)]
  have hcorr : mean (fun x => winner P x * walk univ x) ≤
      √(s:ℝ)+2*√(error P f*k) + 32*√(mean (cost P))/√(k:ℝ) := by
    simp_rw [he,mul_add,mean_add]
    exact add_le_add (add_le_add (first_estimate P s hs) (middle_correlation P k hf))
      (tail_estimate P k hk)
  have hupper := mul_le_mul_of_nonneg_right (show center n ≤ (n:ℝ) by
    unfold center
    have : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    linarith) (show 0 ≤ √(s:ℝ)+2*√(error P f*k) + 32*√(mean (cost P))/√(k:ℝ) by positivity)
  have hc := (mul_le_mul_of_nonneg_left hcorr (show 0 ≤ center n by unfold center; positivity)).trans hupper
  have hk' : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have ht : (n:ℝ) * (32*√(mean (cost P))/√(k:ℝ)) ≤ mean (cost P) + 256*(n:ℝ)^2/k := by
    have h0 := mean_cost_nonneg P
    have hroot := Real.sq_sqrt hk'.le
    have hsq := sq_nonneg (√(mean (cost P))*√(k:ℝ)-16*n)
    rw [sub_sq,mul_pow,Real.sq_sqrt h0,hroot] at hsq
    rw [← mul_div_assoc]
    have hu : (0:ℝ) < √(k:ℝ) := by positivity
    apply (mul_le_mul_iff_left₀ hk').mp
    rw [add_mul,div_mul_cancel₀ _ hk'.ne']
    calc
      _ = (n:ℝ)*(32*√(mean (cost P)))*√(k:ℝ) := by
        conv_lhs => rhs; rw [← hroot]
        field_simp
      _ ≤ _ := by nlinarith
  have hu : (∑ i : Fin n, |deviation i|) ≤ (n:ℝ)^2/4 := centered_sum_upper n
  linarith [expected_identity P]

end
end TwoBaskets.Information

namespace TwoBaskets.Information
noncomputable section
open Finset Real TwoBaskets.Upper
variable {n : ℕ}

/-- Every policy with substantial excess leaves a uniform positive probability of
mistake for every prediction made too early.  Here r is the real cube root of n. -/
theorem early (P : Policy n) {r c : ℝ} (hr : 2≤r) (hn : r^3=n)
    (hc : 0<c) (hc1 : c≤1) (hl : 1≤c*r)
    (gain : c*r^4 ≤ mean (payoff P) - (3*(n:ℝ)^2+n)/8)
    {s : ℕ} (hs : (s:ℝ) ≤ c^2*r^2/16) {f : Draws n → Bool} (hf : Available s f) :
    c^3/8192 ≤ error P f := by
  have hr0 : 0<r := by linarith
  let k := ⌈1024*r^2/c⌉₊
  have hkl := Nat.le_ceil (1024*r^2/c)
  have hku := Nat.ceil_lt_add_one (show 0≤1024*r^2/c by positivity)
  change 1024*r^2/c ≤ (k:ℝ) at hkl
  change (k:ℝ) < 1024*r^2/c + 1 at hku
  have small : (s:ℝ) ≤ r^2 := by
    apply hs.trans
    have hh : c^2≤1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg r)]
  have skn : s<n := by
    exact_mod_cast (show (s:ℝ)<n by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg r)])
  have hk1 : 1024*r^2 ≤ c*k := by rw [mul_comm c]; exact (div_le_iff₀ hc).mp hkl
  have hk2 : c*k ≤ 2048*r^2 := by
    have hh := (lt_div_iff₀ hc).mp (show (k:ℝ)-1<1024*r^2/c by linarith)
    nlinarith
  have hkr : 1024*r^2 ≤ (k:ℝ) := by
    apply hk1.trans
    simpa using (mul_le_mul_of_nonneg_right hc1 (show 0 ≤ (k:ℝ) by positivity))
  have hk4 : 4≤k := by exact_mod_cast (show (4:ℝ)≤k by nlinarith)
  have hsk : s≤k := by exact_mod_cast (show (s:ℝ)≤k by nlinarith)
  have hbound := forecast_gain P skn hsk hk4 hf
  by_contra! hbad
  have hδ : error P f*k ≤ c^2*r^2/4 := by
    calc
      _ ≤ (c^3/8192)*(k:ℝ) := mul_le_mul_of_nonneg_right hbad.le (by positivity)
      _ = (c^2/8192)*(c*k) := by ring
      _ ≤ (c^2/8192)*(2048*r^2) := by gcongr
      _ = _ := by ring
  have hroot : √(s:ℝ) ≤ c*r/4 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith⟩
  have herr : √(error P f*k) ≤ c*r/2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith⟩
  have htail : 256*(n:ℝ)^2/k ≤ c*r^4/4 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<k),← hn]
    nlinarith [mul_le_mul_of_nonneg_left hk1 (show 0≤r^4 by positivity)]
  have hpref : (n:ℝ)*(√(s:ℝ)+2*√(error P f*k)) ≤ 5*c*r^4/4 := by
    rw [← hn]
    calc
      _ ≤ r^3*(c*r/4+2*(c*r/2)) := by gcongr
      _ = _ := by ring
  have hlin : (n:ℝ) ≤ c*r^4 := by
    rw [← hn]
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0≤r^3 by positivity)]
  linarith [show 0<c*r^4 by positivity]

#print axioms early
#print axioms late
end
end TwoBaskets.Information
