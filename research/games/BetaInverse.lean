import research.games.BetaCutoff

namespace BetaGame
noncomputable section

/-- Inverse description used in Chaunier's answer, with n tosses and b fixed. -/
def AlphaCut (n : ℕ) (b a : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ a' : ℝ, 0 < a' → (ratio n a' b = 1 ↔ a ≤ a')

theorem inverse_cutoff (n : ℕ) {a : ℝ} (ha : 0<a) (hn : 0<n) :
    AlphaCut n (cutoff n a) a := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨hb,he⟩ := cutoff_spec k ha
    let b := cutoff (k+1) a
    change 0<b at hb
    change test k a b = 1 at he
    refine ⟨ha,hb,?_⟩
    intro a' ha'
    change ratio (k+1) a' b = 1 ↔ a≤a'
    constructor
    · intro h
      have ht := (ratio_eq_iff_test k ha' hb).mp h
      by_contra! hh
      have hm : ratio k a (b+1) ≤ ratio k a' (b+1) :=
        ratio_mono k ha' (by positivity) hh.le le_rfl (by positivity)
      have hq : b/(a+k) < b/(a'+k) := by gcongr
      have hr : 0<ratio k a (b+1) := lt_of_lt_of_le zero_lt_one (ratio_ge_one _ _ _)
      have htest : test k a b < test k a' b :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right hq hr)
          (mul_le_mul_of_nonneg_left hm (by positivity))
      linarith
    · intro h
      have hr := (ratio_eq_iff_test k ha hb).mpr he.le
      exact (le_trans (ratio_mono _ ha hb h le_rfl hb) hr.le).antisymm (ratio_ge_one _ _ _)


private theorem ratio_left (n : ℕ) {a : ℝ} (ha : 0<a) (b : ℝ) :
    ContinuousAt (fun x => ratio n x b) a := by
  induction n generalizing a b with
  | zero =>
    simp only [ratio]
    exact continuousAt_const
  | succ n ih =>
    have h1 : ContinuousAt (fun x : ℝ => x+1) a := continuousAt_id.add continuousAt_const
    have hh : ContinuousAt (fun x => ratio n (x+1) b) a :=
      ContinuousAt.comp (f:=fun x : ℝ => x+1) (x:=a) (ih (show 0<a+1 by positivity) b) h1
    have ht : ContinuousAt (fun x : ℝ => b/(x+n)) a :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) (by
        change a+(n:ℝ)≠0
        positivity)
    simp only [ratio]
    exact continuousAt_const.max ((hh.add (ht.mul (ih ha (b+1)))).div_const _)

theorem heads_le_two_pow (n : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    heads n a b ≤ 2^n := by
  induction n generalizing a with
  | zero => simp [heads]
  | succ n ih =>
    rw [heads,pow_succ',mul_comm (2:ℝ) a]
    exact mul_le_mul ((div_le_iff₀ (by positivity)).mpr (by linarith)) (ih (by positivity))
      (heads_pos _ (by positivity) hb).le (by norm_num)

theorem test_identity (k : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    test k a b * (a*heads k (a+1) b) = b*value k a (b+1) := by
  rw [test,value,heads_swap k ha hb]
  field_simp

theorem test_ge_one (k : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b) (h : a*2^k≤b) :
    1 ≤ test k a b := by
  have h1 := mul_le_mul_of_nonneg_left (heads_le_two_pow k (show 0<a+1 by positivity) hb) ha.le
  have h2 := mul_le_mul_of_nonneg_left (value_ge_one k ha (show 0<b+1 by positivity)) hb.le
  apply (mul_le_mul_iff_left₀ (mul_pos ha (heads_pos k (show 0<a+1 by positivity) hb))).mp
  rw [test_identity k ha hb]
  linarith

private theorem enough (n : ℕ) {a b : ℝ} (hb : 0<b) (h : b+n ≤ a) : ratio n a b = 1 := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ] at h
    have ha : 0<a := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    rw [ratio_eq_iff_test n ha hb,test,ih (show 0<b+1 by positivity) (by linarith),mul_one]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem exists_inverse (n : ℕ) {b : ℝ} (hb : 0<b) (hn : 0<n) :
    ∃ a, 0<a ∧ cutoff n a = b := by
  cases n with
  | zero => omega
  | succ k =>
    let L := b/2^k
    let U := b+((k:ℝ)+1)
    have hL : 0<L := by unfold L; positivity
    have hU : 0<U := by unfold U; positivity
    have hlu : L≤U := by
      unfold L U
      have hh : 1≤(2:ℝ)^k := one_le_pow₀ (by norm_num)
      exact (div_le_self hb.le hh).trans (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    have h1 := test_ge_one k hL hb (by unfold L; rw [div_mul_cancel₀ _ (by positivity)])
    have h2 := (ratio_eq_iff_test k hU hb).mp (enough (k+1) hb (by unfold U; rw [Nat.cast_succ]))
    have hc : ContinuousOn (fun x => test k x b) (Set.Icc L U) := by
      intro x hx
      have hx' : 0<x := hL.trans_le hx.1
      have ht : ContinuousAt (fun y : ℝ => b/(y+k)) x :=
        continuousAt_const.div (continuousAt_id.add continuousAt_const)
          (by change x+(k:ℝ)≠0; positivity)
      exact (ht.mul (ratio_left k hx' (b+1))).continuousWithinAt
    obtain ⟨a,ha,he⟩ := intermediate_value_Icc' hlu hc (show (1:ℝ) ∈ Set.Icc _ _ from ⟨h2,h1⟩)
    have hp : 0<a := hL.trans_le ha.1
    refine ⟨a,hp,?_⟩
    change test k a b = 1 at he
    obtain ⟨h0,hc'⟩ := cutoff_spec k hp
    rcases lt_trichotomy (cutoff (k+1) a) b with h|h|h
    · linarith [test_strict k hp h0.le h]
    · exact h
    linarith [test_strict k hp hb.le h]

#print axioms exists_inverse
end
end BetaGame
