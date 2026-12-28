import research.games.BetaRegime
import research.games.BetaCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The small second shape parameter in beta-biased betting

At the threshold for n+1 flips, a = 2^(-n) b (n+1)^b exp(O(b)).
The error bound is uniform in the horizon. Thus the fixed-horizon
equivalent and the simultaneous limit can be different.
-/
namespace BetaGame.Small
noncomputable section
open Real Filter Topology

variable {a b : ℝ}

/-- Adjust the all-in value by removing the factor 2 from every flip. -/
private def cost (n : ℕ) (v b : ℝ) := (n:ℝ)*log 2 - log (heads n v b)

private lemma log_step {v u : ℝ} (hv : 0<v) (hu : 0<u) :
    u/(v+u) ≤ log (v+u) - log v ∧ log (v+u) - log v ≤ u/v := by
  have h1 := log_le_sub_one_of_pos (show 0<v/(v+u) by positivity)
  have h2 := log_le_sub_one_of_pos (show 0<(v+u)/v by positivity)
  rw [log_div hv.ne' (by positivity)] at h1
  rw [log_div (by positivity) hv.ne'] at h2
  constructor
  · linarith only [h1,show v/(v+u)+u/(v+u)=1 by field_simp]
  · linarith only [h2,show (v+u)/v=1+u/v by field_simp]

private lemma cost_bounds (n : ℕ) {v : ℝ} (hv : 0<v) (hb : 0<b) (hb' : b≤1) :
    b*(log (v+1+n)-log (v+1)) ≤ cost n v b ∧
    cost n v b ≤ b*(log (v+n)-log v + (1/v-1/(v+n))) := by
  induction n generalizing v with
  | zero => simp [cost,heads]
  | succ n ih =>
    have hi := ih (show 0<v+1 by positivity)
    have hv' : v + ((n+1:ℕ):ℝ) = v+1+n := by push_cast; ring
    have he : cost (n+1) v b = cost n (v+1) b + (log (v+b)-log v) := by
      unfold cost
      rw [heads,log_mul (by positivity) (heads_pos n (by positivity) hb).ne',
        log_div (by positivity) (by positivity),log_mul (by positivity) hv.ne',Nat.cast_succ]
      ring
    rw [he,hv',show v+1+((n+1:ℕ):ℝ)=v+1+1+n by push_cast; ring]
    obtain ⟨h1,h2⟩ := log_step hv hb
    constructor
    · have hl := mul_le_mul_of_nonneg_left (log_step (show 0<v+1 by positivity) zero_lt_one).2 hb.le
      have hd : b*(1/(v+1)) ≤ b/(v+b) := by
        rw [← mul_div_assoc,mul_one]
        gcongr
      linarith only [hi.1,h1,hl,hd]
    · have hu := mul_le_mul_of_nonneg_left (log_step hv zero_lt_one).1 hb.le
      rw [div_eq_mul_one_div b v] at h2
      linarith only [hi.2,h2,hu]

private lemma favorable (n : ℕ) (ha : 0<a) (hb : 0<b) (hab : b≤a) :
    1 ≤ heads n a b := by
  induction n generalizing a with
  | zero => simp [heads]
  | succ n ih =>
    rw [heads]
    exact one_le_mul_of_one_le_of_one_le
      ((one_le_div (by positivity)).mpr (by linarith)) (ih (by positivity) (by linarith))

private lemma at_cut (n : ℕ) (ha : 0<a) (hb : 0<b)
    (hc : cutoff (n+1) a = b) :
    value n a (b+1) = a/b * heads n (a+1) b ∧
    heads n a (b+1) = b/(a+n) * value n a (b+1) := by
  have he := (cutoff_spec n ha).2
  rw [hc,test] at he
  have hu : ratio n a (b+1) = (a+n)/b := by
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)] at he
    rw [eq_div_iff hb.ne']
    linarith
  unfold value
  rw [hu,heads_swap n ha hb]
  constructor <;> field_simp

private lemma aux_bound (n : ℕ) (hn : 1≤n) (ha : 0<a) (hb : 0<b) (hb' : b≤1/2)
    (hc : cutoff (n+1) a = b) :
    a ≤ 1 ∧ log (value n a (b+1)) ≤ 2*b := by
  have hv := value_ge_one n ha (show 0<b+1 by positivity)
  have hh := payoff_envelope n ha (show 0<b+1 by positivity)
  obtain ⟨he1,he2⟩ := at_cut n ha hb hc
  rw [he2] at hh
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hz : b/(a+n) ≤ b := div_le_self hb.le (by linarith)
  have hv' : value n a (b+1) ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_right (hz.trans hb') (by linarith : 0≤value n a (b+1))]
  constructor
  · have hh1 := favorable n (show 0<a+1 by positivity) hb (by linarith)
    have h : a/b ≤ 2 := (le_mul_of_one_le_right (by positivity) hh1).trans (he1.ge.trans hv')
    linarith [(div_le_iff₀ hb).mp h]
  · have hv0 : 0<value n a (b+1) := by linarith
    linarith only [log_le_sub_one_of_pos hv0, hh, mul_le_mul hz hv' hv0.le hb.le]

/-- Uniform logarithmic estimate at the exact indifference point.
Here n is one less than the number of flips. -/
theorem small_parameter (n : ℕ) (hn : 1≤n) (ha : 0<a) (hb : 0<b) (hb' : b≤1/2)
    (hc : cutoff (n+1) a = b) :
    |log ((2:ℝ)^n * a/b) - b*log (n+1)| ≤ 3*b := by
  have h1 := value_ge_one n ha (show 0<b+1 by positivity)
  obtain ⟨ha',hu⟩ := aux_bound n hn ha hb hb' hc
  have hi := cost_bounds n (show 0<a+1 by positivity) hb (by linarith)
  have he : log ((2:ℝ)^n * a/b) =
      cost n (a+1) b + log (value n a (b+1)) := by
    unfold cost
    rw [(at_cut n ha hb hc).1,log_mul (by positivity) (heads_pos _ (by positivity) hb).ne',
      log_div ha.ne' hb.ne', log_div (by positivity) hb.ne',
      log_mul (by positivity) ha.ne',log_pow]
    ring
  rw [he,abs_le]
  have h2 := log_le_sub_one_of_pos (by positivity : 0<a+1+1)
  have h4 := log_le_log (by positivity : 0<(n:ℝ)+1) (by linarith : (n:ℝ)+1≤a+1+1+n)
  have h5 := log_le_log (by positivity : 0<a+1+n)
    (by nlinarith [Nat.cast_nonneg (α:=ℝ) n] : a+1+(n:ℝ)≤(a+1)*(n+1))
  rw [log_mul (by positivity) (by positivity)] at h5
  have h9 := one_div_le_one_div_of_le zero_lt_one (show 1≤a+1 by linarith)
  have h10 : 0≤1/(a+1+n) := by positivity
  constructor
  · have h : log (n+1) - 2 ≤ log (a+1+1+n)-log (a+1+1) := by linarith
    linarith only [hi.1,log_nonneg h1,mul_le_mul_of_nonneg_left h hb.le,hb]
  · have h : log (a+1+n)-log (a+1)+(1/(a+1)-1/(a+1+n)) ≤ log (n+1)+1 := by
      rw [div_one] at h9
      linarith
    linarith only [hi.2,hu,mul_le_mul_of_nonneg_left h hb.le]

/-- As the second shape tends to zero, the normalized ratio tends to one
along any sequence of horizons, bounded or growing at any speed. -/
theorem uniform_equivalent {A B : ℕ → ℝ} {n : ℕ → ℕ}
    (ha : ∀ i, 0<A i) (hb : ∀ i, 0<B i) (hn : ∀ i, 1 ≤ n i)
    (hc : ∀ i, cutoff (n i+1) (A i) = B i)
    (h : Tendsto B atTop (𝓝 0)) :
    Tendsto (fun i => (2:ℝ)^(n i)*A i/B i / ((n i:ℝ)+1)^(B i)) atTop (𝓝 1) := by
  let g := fun i => log ((2:ℝ)^(n i)*A i/B i) - B i * log ((n i:ℝ)+1)
  have h0 : Tendsto (fun i => 3*B i) atTop (𝓝 0) := by simpa using h.const_mul 3
  have h1 : Tendsto g atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h0.neg) h0
    · filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi
      exact (abs_le.mp (small_parameter _ (hn i) (ha i) (hb i) (le_of_lt hi) (hc i))).1
    · filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi
      exact (abs_le.mp (small_parameter _ (hn i) (ha i) (hb i) (le_of_lt hi) (hc i))).2
  have ht := h1.rexp
  rw [exp_zero] at ht
  apply ht.congr'
  filter_upwards with i
  have hA := ha i
  have hB := hb i
  simp only [g,exp_sub,Real.rpow_def_of_pos (by positivity : 0<(n i:ℝ)+1)]
  rw [exp_log (by positivity),mul_comm (B i)]

#print axioms small_parameter
#print axioms uniform_equivalent
end
end BetaGame.Small
