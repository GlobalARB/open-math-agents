import research.games.TwoBaskets

namespace TwoBaskets
open Finset

theorem centered_sum_upper (n : ℕ) :
    (∑ i : Fin n, |((i.val:ℝ)+1) - ((n:ℝ)+1)/2|) ≤ (n:ℝ)^2/4 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num
  | more n ih _ =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_last, Fin.val_castSucc, Nat.cast_succ, Nat.cast_zero]
    have em (x : ℝ) :
        x+1+1 - ((n:ℝ)+1+1+1)/2 = x+1 - ((n:ℝ)+1)/2 := by ring
    have hh : (0:ℝ) ≤ n := by positivity
    simp_rw [em]
    rw [abs_of_nonpos (by linarith : (0:ℝ)+1 - ((n:ℝ)+1+1+1)/2 ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ (n:ℝ)+1 - ((n:ℝ)+1)/2)]
    linarith

private theorem spread {n : ℕ} (a : ℝ) (S : Finset (Fin n)) :
    (S.card:ℝ)*(S.card-1:ℝ)/4 ≤ ∑ i ∈ S, |(i.val:ℝ)+1-a| := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let l := S.min' h
      let r := S.max' h
      have hl : l ∈ S := min'_mem S h
      have hr : r ∈ S := max'_mem S h
      have sz : S.card ≤ r.val + 1 - l.val := by
        rw [← Nat.card_Icc, ← Finset.card_image_of_injective S Fin.val_injective]
        apply card_le_card
        intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact mem_Icc.mpr ⟨min'_le _ _ hi, le_max' _ _ hi⟩
      have gap : (S.card:ℝ) ≤ r.val+1-(l.val:ℝ) := by
        rw [le_sub_iff_add_le]
        have : S.card + l.val ≤ r.val+1 := by
          have : l.val ≤ r.val := min'_le _ _ hr
          omega
        exact_mod_cast this
      obtain ⟨i, hi, big⟩ : ∃ i ∈ S, ((S.card:ℝ)-1)/2 ≤ |(i.val:ℝ)+1-a| := by
        by_cases half : ((S.card:ℝ)-1)/2 ≤ |(l.val:ℝ)+1-a|
        · exact ⟨l,hl,half⟩
        exact ⟨r,hr,by linarith [le_abs_self ((r.val:ℝ)+1-a), neg_le_abs ((l.val:ℝ)+1-a)]⟩
      have hrec := ih (S.erase i) (erase_ssubset hi)
      have hcard : ((S.erase i).card:ℝ) + 1 = S.card := by
        exact_mod_cast card_erase_add_one hi
      rw [show ((S.erase i).card:ℝ) = S.card-1 by linarith] at hrec
      rw [← add_sum_erase S _ hi]
      linarith
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem centered_sum_lower {n : ℕ} (S : Finset (Fin n)) (hS : 4≤ S.card) :
    (S.card:ℝ)^2/16 ≤ ∑ i ∈ S, |((i.val:ℝ)+1) - ((n:ℝ)+1)/2| := by
  apply le_trans _ (spread _ S)
  have : (4:ℝ) ≤ S.card := by exact_mod_cast hS
  nlinarith

end TwoBaskets

/-! A history-measurable prediction of the eventual winning basket from issued coins. -/
namespace TwoBaskets.Upper
noncomputable section
open Finset
variable {n : ℕ}

def center (n : ℕ) : ℝ := ((n:ℝ)+1)/2
def deviation (i : Fin n) : ℝ := (i.val:ℝ)+1-center n
def issued (n s : ℕ) : Finset (Fin n) := univ.filter (fun i => i.val < s)

theorem issued_card {s : ℕ} (hs : s < n) : (issued n s).card=s := by
  have he : issued n s = Iio (⟨s,hs⟩ : Fin n) := by ext i; simp [issued,Fin.lt_def]
  rw [he,Fin.card_Iio]

def chooseSide (z : ℝ) : ℝ := if 0≤z then 1 else -1

theorem chooseSide_mul (z : ℝ) : chooseSide z * z = |z| := by
  by_cases h : 0 ≤ z
  · simp [chooseSide,h,abs_of_nonneg h]
  · simp [chooseSide,h,abs_of_neg (lt_of_not_ge h)]

theorem side_sq (z : ℝ) : (chooseSide z)^2=1 := by
  unfold chooseSide
  split <;> norm_num

def winner (P : Policy n) (x : Draws n) := chooseSide (diff P x)
def partialScore (P : Policy n) (s : ℕ) (x : Draws n) :=
  ∑ i ∈ issued n s, sign (x i) * deviation (P.coin x i)
def predict (P : Policy n) (s : ℕ) (x : Draws n) :=
  chooseSide (partialScore P s x)
def cost (P : Policy n) (x : Draws n) :=
  ∑ i, (|deviation (P.coin x i)| - winner P x * (sign (x i) * deviation (P.coin x i)))

theorem term_nonneg (P : Policy n) (x : Draws n) (i : Fin n) :
    0 ≤ |deviation (P.coin x i)| - winner P x * (sign (x i) * deviation (P.coin x i)) := by
  rw [sub_nonneg]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  have h : |winner P x| = 1 := by unfold winner chooseSide; split <;> simp
  have h' : |sign (x i)| = 1 := by cases x i <;> simp [sign]
  simp [h,h']

theorem cost_nonneg (P : Policy n) (x : Draws n) : 0 ≤ cost P x :=
  Finset.sum_nonneg fun i _ => term_nonneg P x i

theorem issued_nonneg (P : Policy n) (x : Draws n) {s : ℕ} (hs : s < n) (h4 : 4≤s) :
    (s:ℝ)^2/16 ≤ ∑ i ∈ issued n s, |deviation (P.coin x i)| := by
  have h := (P.legal x).1
  let S := (issued n s).image (P.coin x)
  have hc : S.card = s := (card_image_of_injective _ h).trans (issued_card hs)
  have ht := TwoBaskets.centered_sum_lower S (by omega)
  rw [hc] at ht
  unfold S at ht
  rw [sum_image h.injOn] at ht
  exact ht

theorem winner_wrong (P : Policy n) (x : Draws n) {s : ℕ} (hs : s<n) (h4 : 4≤s)
    (hw : winner P x ≠ predict P s x) : (s:ℝ)^2/16 ≤ cost P x := by
  have hp : winner P x * partialScore P s x ≤ 0 := by
    unfold winner predict chooseSide at hw
    unfold winner chooseSide
    split_ifs at hw ⊢ <;> first | contradiction | simp_all <;> linarith
  apply (issued_nonneg P x hs h4).trans
  calc
    _ ≤ (∑ i ∈ issued n s, |deviation (P.coin x i)|) - winner P x * partialScore P s x :=
      by linarith
    _ = ∑ i ∈ issued n s, (|deviation (P.coin x i)| - winner P x *
        (sign (x i) * deviation (P.coin x i))) := by rw [partialScore,mul_sum,sum_sub_distrib]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => term_nonneg P x i)

theorem predictor_cost (P : Policy n) (x : Draws n) {s : ℕ} (hs : s<n) (h4 : 4≤s) :
    (s:ℝ)^2 * (winner P x - predict P s x)^2 ≤ 64*cost P x := by
  by_cases hw : winner P x = predict P s x
  · simpa [hw] using mul_nonneg (by norm_num : (0:ℝ)≤64) (cost_nonneg P x)
  have h1 := side_sq (diff P x)
  have h2 := side_sq (partialScore P s x)
  change (winner P x)^2=1 at h1
  change (predict P s x)^2=1 at h2
  have h3 : (winner P x - predict P s x)^2 ≤ 4 := by
    nlinarith [sq_nonneg (winner P x + predict P s x)]
  apply (mul_le_mul_of_nonneg_left h3 (sq_nonneg (s:ℝ))).trans
  linarith [winner_wrong P x hs h4 hw]

theorem predict_known (P : Policy n) (s : ℕ) (i : Fin n) (hi : s ≤ i.val)
    (x y : Draws n) (he : ∀ j, j≠i → x j=y j) : predict P s x=predict P s y := by
  unfold predict
  apply congrArg chooseSide
  apply sum_congr rfl
  intro j hj
  have hj' := (mem_filter.mp hj).2
  rw [he j (by omega),P.online x y j (by intro k hk; exact he k (by omega))]

def walk (S : Finset (Fin n)) (x : Draws n) := ∑ i ∈ S, sign (x i)

/-- Deterministic decomposition, with the entire nonnegative mismatch cost subtracted. -/
theorem diff_identity (P : Policy n) (x : Draws n) :
    |diff P x| = (∑ i : Fin n, |deviation i|) +
                 center n * (winner P x * walk univ x) - cost P x := by
  have he := (Equiv.ofBijective (P.coin x) (P.legal x)).sum_comp (fun i => |deviation i|)
  change (∑ i, |deviation (P.coin x i)|) = ∑ i : Fin n, |deviation i| at he
  rw [← chooseSide_mul,← he,cost,sum_sub_distrib]
  change winner P x * diff P x = _
  unfold diff walk
  simp only [mul_sum]
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold deviation
  ring
end
end TwoBaskets.Upper

/-! Correlating the eventual winner with independent blocks after the prediction time. -/
namespace TwoBaskets.Upper
noncomputable section
open Finset Real
variable {n : ℕ}

theorem cs_mean (f g : Draws n → ℝ) :
    mean (fun x => f x * g x) ^ 2 ≤
    mean (fun x => f x ^ 2) * mean (fun x => g x ^ 2) := by
  unfold mean
  rw [div_pow,div_mul_div_comm,sq (2 ^ n : ℝ)]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq univ f g) (by positivity)

theorem mean_cost_nonneg (P : Policy n) : 0 ≤ mean (cost P) :=
  div_nonneg (sum_nonneg (fun x _ => cost_nonneg P x)) (by positivity)

def block (n s : ℕ) : Finset (Fin n) := univ.filter fun i => s ≤ i.val ∧ i.val < 2*s
def tail (n s : ℕ) : Finset (Fin n) := univ.filter fun i => s ≤ i.val

theorem block_card (n s : ℕ) : (block n s).card ≤ s := by
  have h : (block n s).card ≤ (Ico s (2*s)).card := by
    apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro i hi
    exact mem_Ico.mpr (mem_filter.mp hi).2
  rw [Nat.card_Ico] at h
  omega

theorem first_estimate (P : Policy n) (s : ℕ) (hs : s<n) :
    mean (fun x => winner P x * walk (issued n s) x) ≤ √(s:ℝ) := by
  have h := cs_mean (winner P) (walk (issued n s))
  simp only [winner,side_sq,walk,second_moment,mean_const,one_mul,issued_card hs] at h
  exact Real.le_sqrt_of_sq_le h

theorem block_estimate (P : Policy n) (s : ℕ) (hs : s<n) (h4 : 4≤s) :
    mean (fun x => winner P x * walk (block n s) x) ≤
      8 * √(mean (cost P)) / √(s:ℝ) := by
  have horth : mean (fun x => predict P s x * walk (block n s) x) = 0 :=
    orthogonal (predict P s) _ (fun i hi => predict_known P s i (mem_filter.mp hi).2.1)
  have hcs := cs_mean (fun x => winner P x - predict P s x) (walk (block n s))
  simp only [sub_mul,mean_sub,horth,sub_zero] at hcs
  have hm : mean (fun x => walk (block n s) x ^ 2) = ((block n s).card:ℝ) :=
    second_moment _
  rw [hm] at hcs
  have hp := mean_mono (predictor_cost P · hs h4)
  rw [mean_scale,mean_scale] at hp
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hb := mean_cost_nonneg P
  have hce : ((block n s).card:ℝ) ≤ s := by exact_mod_cast block_card n s
  have h := calc
    (s:ℝ)^2 * mean (fun x => winner P x * walk (block n s) x) ^ 2 ≤
        (s:ℝ)^2 * (mean (fun x => (winner P x - predict P s x)^2) * (block n s).card) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ ≤ 64 * mean (cost P) * (s:ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul hp hce (by positivity) (by positivity)
  rw [le_div_iff₀ (by positivity : 0 < √(s:ℝ))]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hs'.le,Real.sq_sqrt hb]
  apply (mul_le_mul_iff_right₀ hs').mp
  linarith

theorem tail_step (s : ℕ) (x : Draws n) :
    walk (tail n s) x = walk (block n s) x + walk (tail n (2*s)) x := by
  have he : tail n s = block n s ∪ tail n (2*s) := by
    ext i
    simp only [block,tail,mem_filter,mem_union,mem_univ,true_and]
    omega
  have hd : Disjoint (block n s) (tail n (2*s)) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (not_lt.mpr (mem_filter.mp hj).2) (mem_filter.mp hi).2.2
  unfold walk
  rw [he,sum_union hd]

theorem root_step (s : ℕ) (h4 : 4≤s) (b : ℝ) (hb : 0≤b) :
    8*b / √(s:ℝ) + 32*b / √((2*s:ℕ):ℝ) ≤ 32*b / √(s:ℝ) := by
  have hs : 0<(s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have bound : 4*√(s:ℝ) ≤ 3*√((2*s:ℕ):ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt hs.le,sq_sqrt (by positivity)]
    push_cast
    linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left bound hb]

theorem tail_estimate (P : Policy n) (s : ℕ) (h4 : 4≤s) :
    mean (fun x => winner P x * walk (tail n s) x) ≤
      32 * √(mean (cost P)) / √(s:ℝ) := by
  by_cases hs : s<n
  · have h := tail_estimate P (2*s) (by omega)
    simp_rw [tail_step s,mul_add,mean_add]
    exact (add_le_add (block_estimate P s hs h4) h).trans
      (root_step s h4 _ (Real.sqrt_nonneg _))
  · have he : tail n s=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have := (mem_filter.mp hi).2
      omega
    simp only [he,walk,sum_empty,mul_zero,mean_const]
    positivity
termination_by n-s
decreasing_by omega

theorem all_estimate (P : Policy n) {s : ℕ} (h4 : 4≤s) (hs : s<n) :
    mean (fun x => winner P x * walk univ x) ≤
      √(s:ℝ) + 32 * √(mean (cost P)) / √(s:ℝ) := by
  have he (x : Draws n) : walk univ x = walk (issued n s) x + walk (tail n s) x := by
    have hj : (univ : Finset (Fin n)) = issued n s ∪ tail n s := by
      ext i
      simp only [issued,tail,mem_filter,mem_union,mem_univ,true_and,true_iff]
      exact lt_or_ge i.val s
    unfold walk
    rw [hj,sum_union (by
      apply disjoint_left.mpr
      intro i hi hj'
      exact (not_lt.mpr (mem_filter.mp hj').2) (mem_filter.mp hi).2)]
  simp_rw [he,mul_add,mean_add]
  exact add_le_add (first_estimate P s hs) (tail_estimate P s h4)
end
end TwoBaskets.Upper

/-!
# Upper bound for the optional choice of basket

Every online coin placement rule has expected payoff at most
(3 n² + n)/8 + 130 n^(4/3) for n ≥ 8.  The deterministic, history-computable
sign of the partial centered score predicts which basket will win.  Mistakes
force quadratic cost in the number of coins already placed.
-/
namespace TwoBaskets.Upper
noncomputable section
open Finset Real
variable {n : ℕ}

theorem gap_bound (P : Policy n) (s : ℕ) (hs : s<n) (h4 : 4≤s) :
    mean (fun x => |diff P x|) ≤ (n:ℝ)^2/4 +
      center n * (√(s:ℝ) + 32 * √(mean (cost P)) / √(s:ℝ)) - mean (cost P) := by
  simp_rw [diff_identity]
  rw [mean_sub,mean_add,mean_const,mean_scale]
  exact sub_le_sub (add_le_add (centered_sum_upper n)
    (mul_le_mul_of_nonneg_left (all_estimate P h4 hs) (by unfold center; positivity))) le_rfl

private theorem optimize {r b m u : ℝ} (hr : 2≤r) (hb : 0≤b)
    (hm' : m≤r^3) (hu : r≤u) (hu' : u≤2*r) :
    m * (u + 32 * √b / u) - b ≤ 258*r^4 := by
  have hur : 0<u := by linarith
  have hr' : 0<r := by linarith
  have hfirst : m*u ≤ 2*r^4 := calc
    _ ≤ r^3*(2*r) := by gcongr
    _ = _ := by ring
  have hsecond : m*(32*√b/u) ≤ 32*r^2*√b := by
    rw [← mul_div_assoc,div_le_iff₀ hur]
    calc
      _ ≤ r^3*(32*√b) := by gcongr
      _ = 32*r^2*√b*r := by ring
      _ ≤ 32*r^2*√b*u := by gcongr
  rw [mul_add]
  nlinarith [sq_nonneg (√b - 16*r^2),sq_sqrt hb]

private theorem upper_at_cube (P : Policy n) {r : ℝ} (hr : 2≤r) (hn : r^3=n) :
    mean (payoff P) - (3*(n:ℝ)^2+n)/8 ≤ 130*r^4 := by
  let s := ⌈r^2⌉₊
  have hsl : r^2 ≤ (s:ℝ) := Nat.le_ceil _
  have hsu : (s:ℝ) < r^2+1 := Nat.ceil_lt_add_one (sq_nonneg r)
  have h4r : (4:ℝ) ≤ s := by nlinarith
  have h4 : 4≤s := by exact_mod_cast h4r
  have hs : s<n := by
    have : (s:ℝ)<n := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg r)]
    exact_mod_cast this
  have hrpos : 0<r := by linarith
  have hm : center n ≤ r^3 := by
    unfold center
    have : (4:ℝ) < n := by exact_mod_cast (show 4<n by omega)
    linarith
  have h1 : r ≤ √(s:ℝ) := Real.le_sqrt_of_sq_le hsl
  have h2 : √(s:ℝ) ≤ 2*r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity)]
    nlinarith
  have hopt := optimize hr (mean_cost_nonneg P) hm h1 h2
  have hd := gap_bound P s hs h4
  have hh : (n:ℝ) ≤ r^4 := by
    rw [← hn]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  have eq : mean (payoff P) = ((n:ℝ)*(n+1)/2 + mean (fun x => |diff P x|))/2 := by
    have he (x : Draws n) : 2*payoff P x = (n:ℝ)*(n+1)/2 + |diff P x| := by
      unfold payoff
      ring
    apply (eq_div_iff (by norm_num : (2:ℝ)≠0)).2
    rw [mul_comm,← mean_scale]
    simp only [he]
    rw [mean_add,mean_const]
  rw [eq]
  linarith

/-- Universal upper bound for Jehn's online two-basket allocation game. -/
theorem upper (P : Policy n) (hn : 8≤n) :
    mean (payoff P) - (3*(n:ℝ)^2+n)/8 ≤ 130*(n:ℝ)^((4:ℝ)/3) := by
  let r := (n:ℝ)^((1:ℝ)/3)
  have h0 : (0:ℝ)≤n := by positivity
  have he : r^3=(n:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast h0]
    norm_num
  have hr : 2≤r := by
    by_contra! h
    have hs := pow_lt_pow_left₀ h (show 0 ≤ r by unfold r; positivity) (by decide : (3:ℕ)≠0)
    rw [he] at hs
    have : (8:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hr4 : r^4=(n:ℝ)^((4:ℝ)/3) := by
    unfold r
    rw [← Real.rpow_mul_natCast h0]
    norm_num
  rw [← hr4]
  exact upper_at_cube P hr he

#print axioms upper
end
end TwoBaskets.Upper
