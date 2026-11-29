import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.SpecialFunctions.Exp
/-!
# The distribution of hitting probabilities across unequal-length Bernoulli word races

Solution of Question 24 of Drexel, Peng and Richey,
*Word length, bias and bijections in Penney's ante*, Electronic Journal of Combinatorics
32(4) (2025), P4.57. The final theorem question24 uses a strict first-occurrence race on the infinite
Bernoulli product measure. The paper is available at https://doi.org/10.37236/13609.
-/

open Filter Finset Topology
namespace Penney.Q24

theorem central_square_bound (n : ℕ) :
    (n.centralBinom : ℝ)^2 * (n+1) ≤ 16^n := by
  induction n with
  | zero => norm_num [Nat.centralBinom]
  | succ n ih =>
    have hr : ((n:ℝ)+1) * ((n+1).centralBinom : ℝ) =
        2*(2*(n:ℝ)+1)*n.centralBinom := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hn : 0<(n:ℝ)+1 := by positivity
    have ha : (2*(n:ℝ)+1)^2*(n+2) ≤ 4*(n+1)^3 := by nlinarith
    push_cast
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hn)).mp
    calc
      _ = (((n:ℝ)+1) * ((n+1).centralBinom:ℝ))^2 * (n+2) := by ring
      _ = (2*(2*(n:ℝ)+1)*n.centralBinom)^2 *(n+2) := by rw [hr]
      _ = 4*(n.centralBinom:ℝ)^2 * ((2*(n:ℝ)+1)^2*(n+2)) := by ring
      _ ≤ 4*(n.centralBinom:ℝ)^2 * (4*(n+1)^3) := by gcongr
      _ = ((n.centralBinom:ℝ)^2*(n+1)) * 16 * (n+1)^2 := by ring
      _ ≤ (16:ℝ)^n*16*((n:ℝ)+1)^2 := by gcongr
      _ = _ := by rw [pow_succ]; ring

theorem max_atom (n k : ℕ) :
    ((2*n).choose k : ℝ)/(4:ℝ)^n ≤ 1/Real.sqrt (n+1) := by
  have hh : (0:ℝ)<Real.sqrt (n+1) := Real.sqrt_pos.2 (by positivity)
  have h4 : (0:ℝ) < (4:ℝ)^n := by positivity
  have hs := Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
  have hp : ((4:ℝ)^n)^2 = (16:ℝ)^n := by rw [← pow_mul, mul_comm n, pow_mul]; norm_num
  have he : ((n.centralBinom:ℝ)*Real.sqrt (n+1))^2 ≤ ((4:ℝ)^n)^2 := by
    rw [mul_pow,hs,hp]
    exact central_square_bound n
  have he' : ((n.centralBinom:ℝ)*Real.sqrt (n+1)) ≤ (4:ℝ)^n := by nlinarith [sq_nonneg ((n.centralBinom:ℝ)*Real.sqrt (n+1) - (4:ℝ)^n)]
  have hk : ((2*n).choose k:ℝ) ≤ n.centralBinom := by exact_mod_cast Nat.choose_le_centralBinom k n
  rw [div_le_div_iff₀ h4 hh]
  simpa only [one_mul] using (mul_le_mul_of_nonneg_right hk hh.le).trans he'

theorem max_atom_any (m k : ℕ) :
    (m.choose k:ℝ)/(2:ℝ)^m ≤ 1/Real.sqrt (m/2+1 : ℕ) := by
  obtain ⟨n,rfl|rfl⟩ : ∃ n, m=2*n ∨ m=2*n+1 := ⟨m/2,by omega⟩
  · have he : (2:ℝ)^(2*n) = 4^n := by rw [pow_mul]; norm_num
    simpa only [Nat.mul_div_cancel_left _ (by decide : 0<2),he,Nat.cast_add_one] using max_atom n k
  · have hh : (2*n+1)/2=n := by omega
    have he : (2:ℝ)^(2*n+1) = 4^n*2 := by rw [pow_succ,pow_mul]; norm_num
    rw [hh,he,Nat.cast_add_one]
    cases k with
    | zero =>
      have h := max_atom n 0
      simp only [Nat.choose_zero_right,Nat.cast_one] at h ⊢
      exact (by gcongr; norm_num : 1/((4:ℝ)^n*2) ≤ 1/4^n) |>.trans h
    | succ k =>
      rw [Nat.choose_succ_succ,Nat.cast_add]
      have h := add_le_add (max_atom n k) (max_atom n (k+1))
      calc
        _ = (((2*n).choose k : ℝ)/4^n+((2*n).choose (k+1):ℝ)/4^n)/2 := by ring
        _ ≤ _ := by linarith

noncomputable def offsetWeight (z : ℕ × ℕ) : ℝ :=
  (1/4:ℝ)^z.1 * ((1/2:ℝ)^z.2 * (1/2))

theorem offsetWeight_hasSum : HasSum offsetWeight (4/3:ℝ) := by
  have h1 := hasSum_geometric_of_lt_one (by norm_num : 0≤(1/4:ℝ)) (by norm_num)
  have h2 := (hasSum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_right (1/2:ℝ)
  have hs := h1.summable.mul_of_nonneg h2.summable (fun n => by positivity) (fun n => by positivity)
  have hh := h1.mul h2 hs
  norm_num at hh
  exact hh

theorem mix_lengths (f : ℕ → ℕ × ℕ → ℝ)
    (hb : ∀ n z, 0 ≤ f n z ∧ f n z ≤ 1)
    (hhalf : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (1/2:ℝ))) :
    Tendsto (fun n => ∑' z, offsetWeight z * f n z) atTop (𝓝 (2/3:ℝ)) := by
  have hweight (z : ℕ × ℕ) : 0 ≤ offsetWeight z := by unfold offsetWeight; positivity
  have h := tendsto_tsum_of_dominated_convergence offsetWeight_hasSum.summable
    (fun z => (tendsto_const_nhds (x := offsetWeight z)).mul (hhalf z))
    (Filter.Eventually.of_forall fun n z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hweight z) (hb n z).1)]
      exact mul_le_of_le_one_right (hweight z) (hb n z).2)
  have hg := (offsetWeight_hasSum.mul_right (1/2:ℝ)).tsum_eq
  norm_num at hg
  rw [hg] at h
  exact h

end Penney.Q24

open Finset
namespace Penney.Q24

/-- A pair is recorded by its one positions in the first word and zero positions in the second. -/
def pairCode {m l : ℕ} (v : Finset (Fin m)) (w : Finset (Fin l)) :
    Finset (Fin m ⊕ Fin l) := v.disjSum wᶜ

def pairEquiv (m l : ℕ) : (Finset (Fin m) × Finset (Fin l)) ≃ Finset (Fin m ⊕ Fin l) where
  toFun x := pairCode x.1 x.2
  invFun s := (s.toLeft,s.toRightᶜ)
  left_inv := by intro x; simp [pairCode]
  right_inv := by intro s; simpa [pairCode] using (Finset.toLeft_disjSum_toRight (u:=s))

theorem pairCode_card {m l : ℕ} (v : Finset (Fin m)) (w : Finset (Fin l)) :
    (pairCode v w).card = v.card + (l-w.card) := by
  simp [pairCode,Finset.card_compl]

theorem pair_score_fiber (m l k : ℕ) :
    ((univ : Finset (Finset (Fin m) × Finset (Fin l))).filter
      (fun x => (pairCode x.1 x.2).card = k)).card = (m+l).choose k := by
  classical
  calc
    _ = ((univ : Finset (Finset (Fin m ⊕ Fin l))).filter (fun s => s.card=k)).card :=
      Finset.card_equiv (pairEquiv m l) (by intro x; simp [pairEquiv])
    _ = _ := by simp

private def compEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Finset ι ≃ Finset ι where
  toFun s := sᶜ
  invFun s := sᶜ
  left_inv := compl_compl
  right_inv := compl_compl

/-- A classifier forced to take opposite values away from a central band differs little from half. -/
theorem central_band_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Finset (Finset ι)) (b : ℕ)
    (hlo : ∀ s : Finset ι, s.card+b < sᶜ.card → s ∈ a)
    (hhi : ∀ s : Finset ι, sᶜ.card+b < s.card → s ∉ a) :
    let m := Fintype.card ι
    let err := (2*b+3)*m.choose (m/2)
    2*a.card ≤ 2^m+err ∧ 2^m ≤ 2*a.card+err := by
  classical
  let m := Fintype.card ι
  let lo := (univ : Finset (Finset ι)).filter (fun s => s.card+b < sᶜ.card)
  let hi := (univ : Finset (Finset ι)).filter (fun s => sᶜ.card+b < s.card)
  let mid := (lo ∪ hi)ᶜ
  have hle : lo.card = hi.card :=
    Finset.card_equiv compEquiv (by intro s; simp [lo,hi,compEquiv])
  have hdis : Disjoint lo hi := Finset.disjoint_left.mpr (by
    intro s hs hq
    have h1 := (Finset.mem_filter.mp hs).2
    have h2 := (Finset.mem_filter.mp hq).2
    omega)
  have ht : lo.card+hi.card+mid.card = 2^m := by
    change lo.card+hi.card+(lo ∪ hi)ᶜ.card = _
    rw [← Finset.card_union_of_disjoint hdis, Finset.card_add_card_compl]
    simp [m]
  have hA : lo.card ≤ a.card := card_le_card fun s hs => hlo _ (mem_filter.mp hs).2
  have hAc : hi.card ≤ aᶜ.card := card_le_card fun s hs =>
    Finset.mem_compl.mpr (hhi _ (mem_filter.mp hs).2)
  have hadd : a.card+aᶜ.card=2^m := by rw [card_add_card_compl]; simp [m]
  let range := Finset.Icc (m/2-b-1) (m/2+b+1)
  have hm : mid ⊆ range.biUnion (fun k => (Finset.univ : Finset ι).powersetCard k) := by
    intro s hs
    have hh : ¬(s.card + b < sᶜ.card) ∧ ¬(sᶜ.card+b < s.card) := by
      simpa [mid,lo,hi,not_or] using hs
    have hsM : s.card+sᶜ.card=m := card_add_card_compl s
    exact mem_biUnion.mpr ⟨s.card, mem_Icc.mpr ⟨by omega,by omega⟩,mem_powersetCard_univ.mpr rfl⟩
  have hr : range.card ≤ 2*b+3 := by
    dsimp [range]; rw [Nat.card_Icc]; omega
  have hcnt : mid.card ≤ (2*b+3)*m.choose (m/2) := by
    calc
      mid.card ≤ _ := card_le_card hm
      _ ≤ ∑ k ∈ range, ((Finset.univ : Finset ι).powersetCard k).card := card_biUnion_le
      _ ≤ ∑ _k ∈ range, m.choose (m/2) := Finset.sum_le_sum (fun k _ => by
        rw [card_powersetCard,card_univ]; exact Nat.choose_le_middle k m)
      _ = range.card*m.choose (m/2) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hr
  change 2*a.card ≤ 2^m+(2*b+3)*m.choose (m/2) ∧ 2^m ≤ 2*a.card+(2*b+3)*m.choose (m/2)
  omega

end Penney.Q24

open Finset Real Filter Topology
namespace Penney.Q24

noncomputable def mass {n : ℕ} (p : ℝ) (v : Finset (Fin n)) : ℝ := p^v.card * (1-p)^(n-v.card)
noncomputable def band (p : ℝ) (d n : ℕ) : ℕ :=
  ⌈(6*log n + d*|log (p*(1-p))|) / log ((1-p)/p)⌉₊

theorem mass_pos {n : ℕ} {p : ℝ} (hp : 0<p) (hp' : p<1)
    (v : Finset (Fin n)) : 0<mass p v := by
  unfold mass
  positivity [sub_pos.mpr hp']

theorem log_mass {n : ℕ} {p : ℝ} (hp : 0<p) (hp' : p<1)
    (v : Finset (Fin n)) :
    log (mass p v) = (n:ℝ)*log (1-p) + v.card*(log p-log (1-p)) := by
  have hq := sub_pos.mpr hp'
  have hc : v.card ≤ n := by simpa using v.card_le_univ
  rw [mass,log_mul (pow_pos hp _).ne' (pow_pos hq _).ne',log_pow,log_pow,Nat.cast_sub hc]
  ring

theorem separate {m l : ℕ} {p : ℝ} (hp : 0<p) (hp' : p<1/2) (hl : l ≤ m) (ht : 0<m+l)
    (v : Finset (Fin m)) (w : Finset (Fin l))
    (s : Finset (Fin m ⊕ Fin l)) (hs : s.card = v.card + (l-w.card)) :
    (s.card + band p (m-l) (m+l) < sᶜ.card →
      (m+l:ℝ)^3 * mass p w ≤ mass p v) ∧
    (sᶜ.card + band p (m-l) (m+l) < s.card →
      (m+l:ℝ)^3 * mass p v ≤ mass p w) := by
  have hp1 : p<1 := by linarith
  have hq := sub_pos.mpr hp1
  have htR : (0:ℝ)<(m:ℝ)+l := by exact_mod_cast ht
  have hβ : 0 < log ((1-p)/p) := log_pos ((one_lt_div hp).mpr (by linarith))
  have hv := mass_pos hp hp1 v
  have hw := mass_pos hp hp1 w
  have wc : w.card ≤ l := by simpa using w.card_le_univ
  have hsR : (s.card:ℝ) = v.card+((l:ℝ)-w.card) := by
    simpa only [Nat.cast_add,Nat.cast_sub wc] using congrArg (Nat.cast : ℕ→ℝ) hs
  have hcR : (s.card:ℝ)+(sᶜ.card:ℝ) = (m:ℝ)+l := by
    exact_mod_cast (by simp : s.card+sᶜ.card=m+l)
  have h_id : 2*(log (mass p v)-log (mass p w)) =
      ((sᶜ.card:ℝ)-s.card)*log ((1-p)/p) + ((m:ℝ)-l)*log (p*(1-p)) := by
    rw [log_mass hp hp1,log_mass hp hp1,log_div hq.ne' hp.ne',log_mul hp.ne' hq.ne']
    rw [show (sᶜ.card:ℝ)=(m:ℝ)+l-s.card by linarith,hsR]
    ring
  have hband0 := Nat.le_ceil ((6*log ((m:ℝ)+l) + ((m:ℝ)-l)*|log (p*(1-p))|)/log ((1-p)/p))
  have hband : 6*log ((m:ℝ)+l) + ((m:ℝ)-l)*|log (p*(1-p))| ≤
      (band p (m-l) (m+l):ℝ)*log ((1-p)/p) := by
    unfold band
    rw [Nat.cast_add,Nat.cast_sub hl]
    exact (div_le_iff₀ hβ).mp hband0
  have hd : (0:ℝ) ≤ (m:ℝ)-l := sub_nonneg.mpr (by exact_mod_cast hl)
  have hlow := mul_le_mul_of_nonneg_left (neg_abs_le (log (p*(1-p)))) hd
  have hhigh := mul_le_mul_of_nonneg_left (le_abs_self (log (p*(1-p)))) hd
  constructor
  · intro h
    have h' : (s.card:ℝ)+(band p (m-l) (m+l):ℝ)<sᶜ.card := by exact_mod_cast h
    have hx := mul_le_mul_of_nonneg_right (le_of_lt (show (band p (m-l) (m+l):ℝ) < (sᶜ.card:ℝ)-s.card by linarith)) hβ.le
    apply (log_le_log_iff (mul_pos (pow_pos htR _) hw) hv).mp
    rw [log_mul (pow_pos htR _).ne' hw.ne',log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [h_id,hband,hx,hlow]
  · intro h
    have h' : (sᶜ.card:ℝ)+(band p (m-l) (m+l):ℝ)<s.card := by exact_mod_cast h
    have hx := mul_le_mul_of_nonneg_right (le_of_lt (show (band p (m-l) (m+l):ℝ) < (s.card:ℝ)-sᶜ.card by linarith)) hβ.le
    apply (log_le_log_iff (mul_pos (pow_pos htR _) hv) hw).mp
    rw [log_mul (pow_pos htR _).ne' hv.ne',log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [h_id,hband,hx,hhigh]

end Penney.Q24

open Filter Real Topology
namespace Penney.Q24

private theorem log_sqrt_rate (u v : ℝ) :
    Tendsto (fun n : ℕ => (u*log n+v)/sqrt n) atTop (𝓝 0) := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hs : Tendsto (fun n : ℕ => (sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ => log n/sqrt n) atTop (𝓝 0) := by simpa [Real.sqrt_eq_rpow,Function.comp_def] using hlog
  have h := (h1.const_mul u).add (hs.const_mul v)
  simp only [mul_zero,add_zero] at h
  apply h.congr
  intro n
  ring

theorem band_rate (p : ℝ) (hp : 0<p) (hp' : p<1/2) (d : ℕ) :
    Tendsto (fun n : ℕ => (2*(band p d n:ℝ)+3)/sqrt ((n/2+1:ℕ):ℝ)) atTop (𝓝 0) := by
  let β := log ((1-p)/p)
  let γ := (d:ℝ)*|log (p*(1-p))|
  have hb : 0<β := log_pos ((one_lt_div hp).mpr (by linarith))
  have hc : 0≤γ := by unfold γ; positivity
  apply squeeze_zero' (Eventually.of_forall (fun x => by positivity)) _ (log_sqrt_rate (24/β) (4*γ/β+10))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hln := log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
  have hc' : (band p d n:ℝ) < (6*log n+γ)/β+1 :=
    Nat.ceil_lt_add_one (div_nonneg (by positivity) hb.le)
  have h1 : 2*(2*(band p d n:ℝ)+3) ≤ (24/β)*log n+(4*γ/β+10) := by
    calc
      _ ≤ 2*(2*((6*log n+γ)/β+1)+3) := by linarith
      _ = _ := by ring
  have h2 : sqrt n ≤ 2*sqrt ((n/2+1:ℕ):ℝ) := by
    have ha : (n:ℝ) ≤ 4*((n/2+1:ℕ):ℝ) := by exact_mod_cast (show n ≤ 4*(n/2+1) by omega)
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ)≤2), ← Real.sqrt_mul (sq_nonneg 2)]
    apply Real.sqrt_le_sqrt
    norm_num
    simpa only [Nat.cast_add_one] using ha
  apply (div_le_div_iff₀ (sqrt_pos.mpr (by positivity)) (sqrt_pos.mpr hn0)).mpr
  calc
    _ ≤ (2*(band p d n:ℝ)+3)*(2*sqrt ((n/2+1:ℕ):ℝ)) := by gcongr
    _ = (2*(2*(band p d n:ℝ)+3))*sqrt ((n/2+1:ℕ):ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sqrt_nonneg _)

end Penney.Q24

open Filter Finset Real Topology
namespace Penney.Q24

abbrev WinFn := ∀ {m l : ℕ}, Finset (Fin m) → Finset (Fin l) → ℝ
noncomputable def accepted (win : WinFn) (α : ℝ) (m l : ℕ) : Finset (Finset (Fin m ⊕ Fin l)) := by
  classical
  exact univ.filter (fun s => α ≤ win s.toLeft s.toRightᶜ)

theorem accepted_count (win : WinFn) (α : ℝ) (m l : ℕ) :
    (accepted win α m l).card =
      (univ.filter (fun z : Finset (Fin m) × Finset (Fin l) => α ≤ win z.1 z.2)).card := by
  classical
  symm
  apply Finset.card_equiv (pairEquiv m l)
  intro z
  simp [accepted,pairEquiv,pairCode]

noncomputable def fraction (win : WinFn) (α : ℝ) (m l : ℕ) :=
  ((accepted win α m l).card:ℝ)/(2:ℝ)^(m+l)

theorem fraction_range (win : WinFn) (α : ℝ) (m l : ℕ) :
    0 ≤ fraction win α m l ∧ fraction win α m l ≤ 1 := by
  unfold fraction
  constructor
  · positivity
  · apply (div_le_one (by positivity)).mpr
    exact_mod_cast (by simpa using (accepted win α m l).card_le_univ :
      (accepted win α m l).card ≤ 2^(m+l))

/-- Relative occurrence probabilities that differ by a cubic factor determine a race up to vanishing error. -/
def RaceBounds (p : ℝ) (win : WinFn) (δ : ℕ → ℝ) : Prop :=
  ∀ {m l : ℕ}, 0<m → 0<l →
    ∀ (v : Finset (Fin m)) (w : Finset (Fin l)),
    (((m:ℝ)+l)^3*mass p w ≤ mass p v → 1-δ (m+l) ≤ win v w) ∧
    (((m:ℝ)+l)^3*mass p v ≤ mass p w → win v w ≤ δ (m+l))

theorem fixed_error {p α : ℝ} (hp : 0<p) (hp' : p<1/2) {win : WinFn} {δ : ℕ→ℝ}
    (race : RaceBounds p win δ) {m l : ℕ} (hl : 0<l) (hlm : l≤m)
    (herr : δ (m+l) < min α (1-α)) :
    |fraction win α m l - 1/2| ≤
      (2*(band p (m-l) (m+l):ℝ)+3)/sqrt (((m+l)/2+1:ℕ):ℝ) := by
  classical
  let M := m+l
  let b := band p (m-l) M
  have hpairs (s : Finset (Fin m ⊕ Fin l)) : s.card = s.toLeft.card + (l - s.toRightᶜ.card) := by
    have h : s.toLeft.card+s.toRight.card = s.card := card_toLeft_add_card_toRight
    have hw := s.toRight.card_add_card_compl
    simp only [Fintype.card_fin] at hw
    omega
  have hc := central_band_count (accepted win α m l) b
    (fun s hs => by
      have h := (separate hp hp' hlm (by omega) s.toLeft s.toRightᶜ s (hpairs s)).1 hs
      have h0 := (race (by omega) hl s.toLeft s.toRightᶜ).1 h
      simp only [accepted,mem_filter,mem_univ,true_and]
      linarith [herr.trans_le (min_le_right _ _)])
    (fun s hs => by
      have h := (separate hp hp' hlm (by omega) s.toLeft s.toRightᶜ s (hpairs s)).2 hs
      have h0 := (race (by omega) hl s.toLeft s.toRightᶜ).2 h
      simp only [accepted,mem_filter,mem_univ,true_and,not_le]
      linarith [herr.trans_le (min_le_left _ _)])
  have hpM : 0<(2:ℝ)^M := by positivity
  let c : ℝ := (accepted win α m l).card
  have hh : 2*c ≤ 2^M+(2*(b:ℝ)+3)*(M.choose (M/2):ℝ) ∧
      (2:ℝ)^M ≤ 2*c+(2*(b:ℝ)+3)*(M.choose (M/2):ℝ) := by
    dsimp only [c]
    exact_mod_cast (by simpa only [Fintype.card_sum,Fintype.card_fin] using hc :
      2*(accepted win α m l).card ≤ 2^M+(2*b+3)*M.choose (M/2) ∧
      2^M ≤ 2*(accepted win α m l).card+(2*b+3)*M.choose (M/2))
  have habs : |c/(2:ℝ)^M-1/2| ≤ (2*(b:ℝ)+3)*(M.choose (M/2):ℝ)/(2:ℝ)^M := by
    rw [abs_le]
    constructor <;> field_simp <;> linarith [hh.1,hh.2]
  change |c/(2:ℝ)^M-1/2| ≤ (2*(b:ℝ)+3)/sqrt ((M/2+1:ℕ):ℝ)
  calc
    _ ≤ _ := habs
    _ = (2*(b:ℝ)+3)*((M.choose (M/2):ℝ)/(2:ℝ)^M) := by ring
    _ ≤ (2*(b:ℝ)+3)*(1/sqrt ((M/2+1:ℕ):ℝ)) := by
      exact mul_le_mul_of_nonneg_left (max_atom_any M (M/2)) (by positivity)
    _ = _ := by ring

theorem fixed_fraction {p α : ℝ} (hp : 0<p) (hp' : p<1/2) (ha : 0<α) (ha' : α<1)
    {win : WinFn} {δ : ℕ→ℝ} (race : RaceBounds p win δ)
    (hδ : Tendsto δ atTop (𝓝 0)) (d : ℕ) :
    Tendsto (fun l => fraction win α (l+d) l) atTop (𝓝 (1/2:ℝ)) := by
  let M := fun l : ℕ => (l+d)+l
  have hM : Tendsto M atTop atTop := tendsto_atTop_mono (fun l => by dsimp [M]; omega) tendsto_id
  have hsmall := (hδ.comp hM).eventually_lt_const (show (0:ℝ)<min α (1-α) from lt_min ha (sub_pos.mpr ha'))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ((band_rate p hp hp' d).comp hM)
  filter_upwards [hsmall,eventually_ge_atTop 1] with l he h1
  simpa [M,Real.norm_eq_abs] using fixed_error hp hp' race (l:=l) (m:=l+d) (by omega) (by omega) he

end Penney.Q24

open Filter Finset Real Topology
namespace Penney.Q24

/-- The first offset is n minus the longer length; the second is the positive gap minus one. -/
def lengths (n : ℕ) (z : ℕ×ℕ) := (n-z.1,n-(z.1+z.2+1))

theorem lengths_valid {n : ℕ} {z : ℕ×ℕ} (hz : z.1+z.2+1<n) :
    0 < (lengths n z).2 ∧ (lengths n z).2 < (lengths n z).1 ∧ (lengths n z).1 ≤ n := by
  unfold lengths
  omega

theorem lengths_unique {n m l : ℕ} (h₁ : 0<l) (h₂ : l<m) (h₃ : m≤n) :
    ∃! z : ℕ × ℕ, z.1+z.2+1<n ∧ lengths n z=(m,l) := by
  refine ⟨(n-m,m-l-1),⟨by omega,by unfold lengths; congr 1 <;> omega⟩,?_⟩
  rintro ⟨i,e⟩ ⟨hz,he⟩
  simp only [lengths,Prod.mk.injEq] at he
  apply Prod.ext <;> dsimp at * <;> omega

/-- Exactly the ordered pairs of nonempty binary words with the first strictly longer. -/
noncomputable def a (win : WinFn) (α : ℝ) (n : ℕ) : ℕ :=
  ∑ z ∈ (Finset.range n ×ˢ Finset.range n),
    if z.1+z.2+1<n then (accepted win α (lengths n z).1 (lengths n z).2).card else 0

noncomputable def offsetFraction (win : WinFn) (α : ℝ) (n : ℕ) (z : ℕ×ℕ) : ℝ :=
  if z.1+z.2+1<n then fraction win α (lengths n z).1 (lengths n z).2 else 0

theorem normalized_count (win : WinFn) (α : ℝ) (n : ℕ) :
    (a win α n : ℝ)/(4:ℝ)^n = ∑' z, offsetWeight z * offsetFraction win α n z := by
  classical
  let range := Finset.range n ×ˢ Finset.range n
  rw [tsum_eq_sum (s:=range) (fun z hz => by
    have h : ¬z.1+z.2+1<n := by
      intro h
      exact hz (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩)
    simp [offsetFraction,h])]
  unfold a
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z.1+z.2+1<n
  · simp only [hz,if_true,offsetFraction,fraction,lengths,offsetWeight]
    let c := ((accepted win α (n-z.1) (n-(z.1+z.2+1))).card:ℝ)
    have e : 2*z.1+z.2+1 + ((n-z.1) + (n-(z.1+z.2+1))) = 2*n := by omega
    have hp : (4:ℝ)^z.1 * (2^z.2*2) * 2^((n-z.1)+(n-(z.1+z.2+1))) = 4^n := by
      calc
        _ = (2:ℝ)^(2*z.1+z.2+1 + ((n-z.1) + (n-(z.1+z.2+1)))) := by
          simp only [pow_add,pow_one,pow_mul]
          norm_num
          ring
        _ = 4^n := by rw [e,pow_mul]; norm_num
    change c/4^n = (1/4:ℝ)^z.1*((1/2:ℝ)^z.2*(1/2))*(c/2^((n-z.1)+(n-(z.1+z.2+1))))
    simp only [one_div,inv_pow]
    field_simp
    linear_combination c*hp
  · simp [offsetFraction,hz]

theorem density_of_race_bounds {p α : ℝ} (hp : 0<p) (hp' : p<1/2) (ha : 0<α) (ha' : α<1)
    {win : WinFn} {δ : ℕ→ℝ} (race : RaceBounds p win δ) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (a win α n:ℝ)/(4:ℝ)^n) atTop (𝓝 (2/3:ℝ)) := by
  simp_rw [normalized_count]
  apply mix_lengths
  · intro n z
    by_cases h : z.1+z.2+1<n
    · simpa only [offsetFraction,h,if_true] using fraction_range win α (lengths n z).1 (lengths n z).2
    · simp [offsetFraction,h]
  · rintro ⟨i,e⟩
    have ht : Tendsto (fun n : ℕ => n-(i+e+1)) atTop atTop := by
      apply tendsto_atTop.2
      intro k
      filter_upwards [eventually_ge_atTop (k+i+e+1)] with n hn
      omega
    have h := (fixed_fraction hp hp' ha ha' race hδ (e+1)).comp ht
    apply h.congr'
    filter_upwards [eventually_ge_atTop (i+e+2)] with n hn
    have he : i+e+1<n := by omega
    simp only [Function.comp_apply,offsetFraction,he,if_true,lengths]
    congr 1
    omega

end Penney.Q24

open Finset Filter Topology
namespace Penney.Q24

/-- Count the original pairs directly by the longer and shorter lengths. -/
noncomputable def authorCount (win : WinFn) (α : ℝ) (n : ℕ) : ℕ :=
  ∑ ml ∈ ((Icc 1 n ×ˢ Icc 1 n).filter fun ml : ℕ×ℕ => ml.2 < ml.1),
    (univ.filter (fun z : Finset (Fin ml.1) × Finset (Fin ml.2) => α ≤ win z.1 z.2)).card

theorem authorCount_eq (win : WinFn) (α : ℝ) (n : ℕ) : a win α n = authorCount win α n := by
  classical
  unfold a authorCount
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun z _ => lengths n z)
  · intro z hz
    have h := (mem_filter.mp hz).2
    have hv := lengths_valid h
    have hvl := hv.2.1.le.trans hv.2.2
    simp only [mem_filter,mem_product,mem_Icc]
    omega
  · rintro ⟨i,e⟩ hz ⟨i',e'⟩ hw he
    have hi := (mem_filter.mp hz).2
    have hi' := (mem_filter.mp hw).2
    simp only [lengths,Prod.mk.injEq] at he
    apply Prod.ext <;> dsimp at * <;> omega
  · rintro ⟨m,l⟩ h
    simp only [mem_filter,mem_product,mem_Icc] at h
    obtain ⟨z,⟨hz,hz'⟩,_⟩ := lengths_unique (n:=n) (m:=m) (l:=l) (by omega) (by omega) (by omega)
    refine ⟨z,mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,hz⟩,hz'⟩
  · intro z _
    exact accepted_count ..

theorem author_density_of_race_bounds {p α : ℝ} (hp : 0<p) (hp' : p<1/2)
    (ha : 0<α) (ha' : α<1) {win : WinFn} {δ : ℕ→ℝ}
    (race : RaceBounds p win δ) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (authorCount win α n:ℝ)/(4:ℝ)^n) atTop (𝓝 (2/3:ℝ)) := by
  simp_rw [← authorCount_eq]
  exact density_of_race_bounds hp hp' ha ha' race hδ

end Penney.Q24

/-! Finite-horizon estimates for strict races on a Bernoulli stream.
Words are represented by their sets of one positions. Starts are zero-based,
and a word of length m starting at a finishes at a+m. -/
open MeasureTheory ProbabilityTheory Set
open scoped unitInterval BigOperators
namespace Penney.Q24.Race
noncomputable section

abbrev Stream := ℕ → Bool
abbrev coin (p : unitInterval) := bernoulliMeasure true false p
abbrev streamLaw (p : unitInterval) := Measure.infinitePi (fun _ : ℕ => coin p)
def letters {m : ℕ} (v : Finset (Fin m)) (i : Fin m) : Bool := decide (i ∈ v)
def mass {m : ℕ} (p : unitInterval) (v : Finset (Fin m)) : ℝ :=
  (p:ℝ)^v.card * (1-(p:ℝ))^(m-v.card)
def atStart {m : ℕ} (v : Finset (Fin m)) (a : ℕ) : Set Stream :=
  (fun ω i => ω (a+i.val)) ⁻¹' {letters v}

theorem measurable_atStart {m : ℕ} (v : Finset (Fin m)) (a : ℕ) : MeasurableSet (atStart v a) :=
  (measurableSet_singleton _).preimage (by fun_prop)

private theorem atom {m : ℕ} (p : unitInterval) (v : Finset (Fin m)) :
    (Measure.infinitePi (fun _ : Fin m => coin p)).real {letters v} = mass p v := by
  classical
  rw [measureReal_def, Measure.infinitePi_eq_pi, Measure.pi_singleton, ENNReal.toReal_prod]
  have hc (i : Fin m) : ((coin p) {letters v i}).toReal =
      if i ∈ v then (p : ℝ) else 1-(p:ℝ) := by
    change (coin p).real _ = _
    by_cases h : i ∈ v <;> simp [letters,h]
  simp_rw [hc]
  rw [Finset.prod_ite]
  simp [mass, Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff, Finset.card_compl]

theorem start_mass {m : ℕ} (p : unitInterval) (v : Finset (Fin m)) (a : ℕ) :
    (streamLaw p).real (atStart v a) = mass p v := by
  have hi : Function.Injective (fun i : Fin m => a+i.val) := fun i j h =>
    Fin.ext (Nat.add_left_cancel h)
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => coin p) hi
  rw [← atom, ← h, measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  rfl

private def miss {m : ℕ} (v : Finset (Fin m)) (J : ℕ) : Set Stream :=
  {ω | ∀ j : Fin J, ω ∉ atStart v (j.val*m)}

theorem miss_mass {m : ℕ} (p : unitInterval) (v : Finset (Fin m)) (J : ℕ) :
    (streamLaw p).real (miss v J) = (1-mass p v)^J := by
  classical
  let idx (q : Fin J × Fin m) := q.1.val*m+q.2.val
  have hi : Function.Injective idx := by
    rintro ⟨j,i⟩ ⟨k,h⟩ hh
    have he : j.val*m+i.val=k.val*m+h.val := hh
    have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
    have hj : j.val=k.val := by
      have he' := congrArg (· / m) he
      simpa [Nat.mul_add_div hm, Nat.div_eq_of_lt i.isLt, Nat.div_eq_of_lt h.isLt,
        Nat.mul_comm _ m] using he'
    exact Prod.ext (Fin.ext hj) (Fin.ext (by simpa [hj] using he))
  let blockLaw := Measure.infinitePi (fun _ : Fin m => coin p)
  let E : Set (Fin J → Fin m → Bool) := Set.univ.pi (fun _ => ({letters v}ᶜ : Set (Fin m → Bool)))
  have hE : MeasurableSet E := MeasurableSet.pi (Set.to_countable _) (fun _ _ => (measurableSet_singleton _).compl)
  let F := (MeasurableEquiv.curry (Fin J) (Fin m) Bool) ∘ (fun (ω : Stream) q => ω (idx q))
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hmap : (streamLaw p).map F = Measure.infinitePi (fun _ : Fin J => blockLaw) := by
    rw [show F = _ ∘ _ from rfl, ← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_infinitePi_infinitePi_of_inj hi]
    exact Measure.infinitePi_map_curry (fun (_ : Fin J) (_ : Fin m) => coin p)
  have hpre : miss v J = F ⁻¹' E := by
    ext ω
    change (∀ j : Fin J, _ ) ↔ _
    simp [E,F,Set.mem_pi,idx,atStart,MeasurableEquiv.curry]
    rfl
  rw [hpre, measureReal_def, ← Measure.map_apply hF hE, hmap, Measure.infinitePi_eq_pi,
    Measure.pi_pi, ENNReal.toReal_prod]
  have hx : (blockLaw ({letters v}ᶜ : Set (Fin m → Bool))).toReal = 1-mass p v := by
    change blockLaw.real _ = _
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _), atom]
  simp [hx]

/-- Some completion of v precedes every completion of w, including ties as losses. -/
def wins {m l : ℕ} (v : Finset (Fin m)) (w : Finset (Fin l)) : Set Stream :=
  ⋃ a : ℕ, atStart v a ∩ ⋂ b : ℕ, (if b+l ≤ a+m then (atStart w b)ᶜ else Set.univ)

private theorem mem_wins {m l : ℕ} {v : Finset (Fin m)} {w : Finset (Fin l)} {ω : Stream} :
    ω ∈ wins v w ↔ ∃ a, ω ∈ atStart v a ∧ ∀ b, b+l ≤ a+m → ω ∉ atStart w b := by
  classical
  simp [wins, apply_ite (ω ∈ ·), ite_prop_iff_or]
  grind

private theorem measurable_wins {m l : ℕ} (v : Finset (Fin m)) (w : Finset (Fin l)) :
    MeasurableSet (wins v w) := by
  apply MeasurableSet.iUnion
  intro a
  apply (measurable_atStart v a).inter
  apply MeasurableSet.iInter
  intro b
  split <;> simp [measurable_atStart]

def win {m l : ℕ} (p : unitInterval) (v : Finset (Fin m)) (w : Finset (Fin l)) : ℝ :=
  (streamLaw p).real (wins v w)

private theorem anti {m l : ℕ} (v : Finset (Fin m)) (w : Finset (Fin l)) :
    wins w v ⊆ (wins v w)ᶜ := by
  intro ω hw hv
  obtain ⟨a,ha,ht⟩ := mem_wins.mp hv
  obtain ⟨b,hb,hu⟩ := mem_wins.mp hw
  rcases le_total (a+m) (b+l) with h|h
  · exact hu a h ha
  · exact ht b h hb

/-- Disjoint placements of v provide independent attempts. Every possible start
of w before the horizon is included in the union bound, including overlapping ones. -/
theorem horizon {m l : ℕ} (p : unitInterval) (v : Finset (Fin m)) (w : Finset (Fin l))
    (hl : 0 < l) (J : ℕ) :
    1-win p v w ≤ (1-mass p v)^J + (J*m : ℕ)*mass p w := by
  classical
  let rivals := ⋃ b : Fin (J*m), atStart w b.val
  have hs : (wins v w)ᶜ ⊆ miss v J ∪ rivals := by
    intro ω h
    by_cases hh : ω ∈ miss v J
    · exact Or.inl hh
    · right
      change ¬ ∀ j : Fin J, ω ∉ atStart v (j.val*m) at hh
      push Not at hh
      obtain ⟨j,hj⟩ := hh
      by_contra hn
      apply h
      refine mem_wins.mpr ⟨j.val*m,hj,?_⟩
      intro b hb hw
      have hT : (j.val+1)*m ≤ J*m := Nat.mul_le_mul_right m j.isLt
      have hb' : b < J*m := by rw [Nat.add_mul,one_mul] at hT; omega
      exact hn (Set.mem_iUnion.mpr ⟨(⟨b,hb'⟩ : Fin (J*m)), hw⟩)
  have hr : (streamLaw p).real rivals ≤ (J*m : ℕ)*mass p w := by
    apply (measureReal_iUnion_fintype_le _).trans
    simp [start_mass]
  rw [win, ← probReal_compl_eq_one_sub (measurable_wins v w)]
  calc
    _ ≤ _ := measureReal_mono hs
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add (miss_mass p v J).le hr

def error (N : ℕ) := Real.exp (-(N : ℝ)) + 1/(N:ℝ) + 1/(N:ℝ)^2

theorem separated {m l N : ℕ} (p : unitInterval) (v : Finset (Fin m)) (w : Finset (Fin l))
    (hl : 0 < l) (hm : m ≤ N) (hN : 0 < N) (hr : 0 < mass p v)
    (hsep : (N:ℝ)^3*mass p w ≤ mass p v) :
    1-error N ≤ win p v w := by
  let r := mass p v
  let s := mass p w
  let J := ⌈(N:ℝ)/r⌉₊
  have hR : 0 < r := hr
  have hR1 : r ≤ 1 := by
    dsimp [r]; rw [← start_mass p v 0]; exact measureReal_le_one
  have hS : 0 ≤ s := by
    dsimp [s]; rw [← start_mass p w 0]; exact measureReal_nonneg
  have hNN : (0:ℝ) < N := by exact_mod_cast hN
  have hjlo : (N:ℝ) ≤ (J:ℝ)*r := (div_le_iff₀ hR).mp (Nat.le_ceil _)
  have hjhi : (J:ℝ) ≤ N/r+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)/r)).le
  have he : (1-r)^J ≤ Real.exp (-(N:ℝ)) := calc
    _ ≤ (Real.exp (-r))^J := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
    _ = _ := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hs : s ≤ r/(N:ℝ)^3 := (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hsep)
  have hterm : ((J*m:ℕ):ℝ)*s ≤ 1/(N:ℝ)+1/(N:ℝ)^2 := calc
    _ ≤ ((N:ℝ)/r+1)*N*(r/N^3) := by
      push_cast
      gcongr
    _ = 1/(N:ℝ) + r/(N:ℝ)^2 := by field_simp
    _ ≤ _ := by gcongr
  have hh := horizon p v w hl J
  change 1-win p v w ≤ (1-r)^J+((J*m:ℕ):ℝ)*s at hh
  unfold error
  linarith

theorem rare {m l N : ℕ} (p : unitInterval) (v : Finset (Fin m)) (w : Finset (Fin l))
    (hm : 0 < m) (hl : l ≤ N) (hN : 0 < N) (hs : 0 < mass p w)
    (hsep : (N:ℝ)^3*mass p v ≤ mass p w) :
    win p v w ≤ error N := by
  have h := separated p w v hm hl hN hs hsep
  have h' := measureReal_mono (μ := streamLaw p) (anti w v)
  rw [probReal_compl_eq_one_sub (measurable_wins w v)] at h'
  unfold win at *
  linarith

open Filter Topology in
theorem error_vanishes : Tendsto error atTop (𝓝 0) := by
  have h₁ := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  change Tendsto (fun n : ℕ => Real.exp (-(n:ℝ)) + 1/(n:ℝ) + 1/(n:ℝ)^2) atTop (𝓝 0)
  simpa [Function.comp_def, div_pow] using (h₁.add h₂).add (h₂.pow 2)


end
end Penney.Q24.Race
namespace Penney.Q24
open Filter Topology
open scoped unitInterval

/-- Equation (54) in Question 24 of Drexel, Peng and Richey. Count all ordered
pairs of nonempty binary words of lengths at most n whose longer word has a
strict first-occurrence probability of at least α in the Bernoulli(p) stream. -/
theorem question24 (p : unitInterval) {α : ℝ} (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) < 1/2)
    (ha : 0 < α) (ha' : α < 1) :
    Tendsto (fun n => (authorCount (fun v w => Race.win p v w) α n : ℝ) / (4:ℝ)^n)
      atTop (𝓝 (2/3:ℝ)) := by
  apply author_density_of_race_bounds hp hp' ha ha' (δ := Race.error) _ Race.error_vanishes
  intro m l hm hl v w
  have hp1 : (p:ℝ) < 1 := by linarith
  constructor
  · intro h
    apply Race.separated p v w hl (Nat.le_add_right m l) (by omega) (mass_pos hp hp1 v)
    simpa [mass,Race.mass] using h
  · intro h
    apply Race.rare p v w hm (Nat.le_add_left l m) (by omega) (mass_pos hp hp1 w)
    simpa [mass,Race.mass] using h

#print axioms question24
end Penney.Q24
