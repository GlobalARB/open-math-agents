import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open Filter
open scoped Topology

namespace CloitreA084229

/-- Sum of decimal digits, and the partial sum immediately before position t+3. -/
def ds (x : ℕ) : ℕ := (Nat.digits 10 x).sum

def river : ℕ → ℕ
  | 0 => 3
  | t+1 => river t + ds (river t)

/-- Times of occurrences of 3 through position T, with OEIS's 1-based positions. -/
def hits (T : ℕ) : Finset ℕ :=
  (Finset.range (T+1)).filter fun t => t+3 ≤ T ∧ ds (river t) = 3

private def locations : List ℕ → List ℕ
  | [] => []
  | d::l => List.replicate d 0 ++ (locations l).map Nat.succ

private theorem locations_length (l : List ℕ) : (locations l).length = l.sum := by
  induction l with
  | nil => rfl
  | cons d l ih => simp [locations, ih]

private theorem location_lt {l : List ℕ} {i : ℕ} (hi : i ∈ locations l) : i < l.length := by
  induction l generalizing i with
  | nil => simp [locations] at hi
  | cons d l ih =>
    simp only [locations, List.mem_append, List.mem_replicate, List.mem_map] at hi
    rcases hi with ⟨_, rfl⟩ | ⟨j, hj, rfl⟩
    · simp
    · simpa using ih hj

private theorem succ_weight (l : List ℕ) :
    (l.map fun j => 10^(j+1)).sum = 10 * (l.map fun j => 10^j).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, pow_succ]
    ring

private theorem locations_weight (l : List ℕ) :
    ((locations l).map fun j => 10^j).sum = Nat.ofDigits 10 l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp [locations, Nat.ofDigits_cons, List.map_map, Function.comp_def, succ_weight, ih]

private theorem ds_pos {x : ℕ} (hx : 0 < x) : 0 < ds x := by
  by_contra! h
  have hz : (locations (Nat.digits 10 x)).length = 0 := by rw [locations_length]; exact Nat.eq_zero_of_le_zero h
  have he := locations_weight (Nat.digits 10 x)
  rw [List.length_eq_zero_iff.mp hz] at he
  simp [Nat.ofDigits_digits] at he
  omega

private theorem river_pos (t : ℕ) : 0 < river t := by
  induction t with
  | zero => decide
  | succ t ih => simpa only [river] using Nat.add_pos_left ih _

private theorem river_strict : StrictMono river :=
  strictMono_nat_of_lt_succ fun t => by simpa [river] using ds_pos (river_pos t)

private theorem sum_bound (l : List ℕ) (h : ∀ j ∈ l, j ≤ 9) : l.sum ≤ 9*l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hj := h j (by simp)
    have hl := ih (fun k hk => h k (by simp [hk]))
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem ds_bound {x D : ℕ} (hx : x < 10^D) : ds x ≤ 9*D := by
  exact (sum_bound _ (fun j hj => by have := Nat.digits_lt_base (by decide : 1 < 10) hj; omega)).trans
    (Nat.mul_le_mul_left 9 ((Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hx))

private theorem river_bound {D T : ℕ} (hT : 3+9*D*T < 10^D) {t : ℕ} (ht : t ≤ T) :
    river t ≤ 3+9*D*t := by
  induction t with
  | zero => simp [river]
  | succ t ih =>
    have h := ih (by omega)
    have h' := Nat.mul_le_mul_left (9*D) (show t ≤ T by omega)
    have hds := ds_bound (D := D) (x := river t) (by omega)
    rw [river, Nat.mul_succ]
    omega

private def threePowers (D : ℕ) : Finset ℕ :=
  Finset.univ.image fun p : Fin D × Fin D × Fin D => 10^p.1.val + 10^p.2.1.val + 10^p.2.2.val

private theorem mem_threePowers {x D : ℕ} (hx : x < 10^D) (hs : ds x = 3) :
    x ∈ threePowers D := by
  have hd := (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hx
  obtain ⟨a,b,c,habc⟩ := List.length_eq_three.mp ((locations_length _).trans hs)
  have hm : ∀ i ∈ [a,b,c], i < D := by
    intro i hi
    exact (location_lt (habc ▸ hi : i ∈ locations (Nat.digits 10 x))).trans_le hd
  refine Finset.mem_image.mpr ⟨(⟨a,hm a (by simp)⟩,⟨b,hm b (by simp)⟩,⟨c,hm c (by simp)⟩), Finset.mem_univ _, ?_⟩
  have he := locations_weight (Nat.digits 10 x)
  simpa [habc, Nat.add_assoc, Nat.ofDigits_digits] using he

theorem hits_le {D T : ℕ} (hT : 3+9*D*T < 10^D) : (hits T).card ≤ D^3 := by
  have sub : (hits T).image river ⊆ threePowers D := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ht', hs⟩ := (Finset.mem_filter.mp ht).2
    have htT : t ≤ T := by omega
    have hr := river_bound hT htT
    have := Nat.mul_le_mul_left (9*D) htT
    exact mem_threePowers (by omega) hs
  calc
    (hits T).card = ((hits T).image river).card := (Finset.card_image_of_injective _ river_strict.injective).symm
    _ ≤ (threePowers D).card := Finset.card_le_card sub
    _ ≤ Finset.univ.card (α := Fin D × Fin D × Fin D) := Finset.card_image_le
    _ = D^3 := by simp [pow_succ, Nat.mul_assoc]

private theorem choose_digits (K e : ℕ) : ∃ D : ℕ, 1 ≤ D ∧ K * D^e < 10^D := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1:ℝ)<10)
  have ev := lim.eventually (gt_mem_nhds (show (0:ℝ) < 1/(K+1) by positivity))
  obtain ⟨D, hD, hd⟩ := ((eventually_ge_atTop (1:ℕ)).and ev).exists
  change (D:ℝ)^e / 10^D < 1/((K:ℝ)+1) at hd
  have hr := (div_lt_div_iff₀ (by positivity : (0:ℝ)<10^D) (by positivity : (0:ℝ)<(K:ℝ)+1)).mp hd
  have hh : (K:ℝ) * D^e < 10^D := by nlinarith [show (0:ℝ) ≤ D^e by positivity]
  exact ⟨D,hD,by exact_mod_cast hh⟩

/-- For every polynomial growth exponent and constant, a positive index misses its deadline. -/
theorem no_polynomial_bound (e C : ℕ) : ∃ n : ℕ, 0 < n ∧ (hits (C*n^e)).card < n := by
  obtain ⟨D,hD,hd⟩ := choose_digits (3+9*C*2^e) (3*e+1)
  have hD3 : 1 ≤ D^3 := one_le_pow₀ hD
  have hDn : 1 ≤ D^(3*e+1) := one_le_pow₀ hD
  have hp := Nat.pow_le_pow_left (show D^3+1 ≤ 2*D^3 by omega) e
  have hh : 3+9*D*(C*(D^3+1)^e) ≤ (3+9*C*2^e)*D^(3*e+1) := by
    calc
      _ ≤ 3*D^(3*e+1) + 9*D*(C*(2*D^3)^e) := by gcongr; omega
      _ = _ := by rw [mul_pow, ← pow_mul, pow_succ]; ring
  exact ⟨D^3+1, by omega, Nat.lt_succ_of_le (hits_le (hh.trans_lt hd))⟩

/-- Cloitre's 2003 proposed cubic deadline for every nth occurrence is false. -/
theorem A084229 : ¬ ∃ C : ℕ, ∀ n : ℕ, 0 < n → n ≤ (hits (C*n^3)).card := by
  rintro ⟨C,h⟩
  obtain ⟨n,hn,hbad⟩ := no_polynomial_bound 3 C
  exact (Nat.not_le_of_gt hbad) (h n hn)

#print axioms A084229
end CloitreA084229
