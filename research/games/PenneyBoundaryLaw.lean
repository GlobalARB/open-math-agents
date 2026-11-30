import research.games.PenneyBalancedBoundary
import research.games.PenneyBoundaryFibers

open Finset Filter Topology
open Penney.BoundaryFibers Penney.BalancedBoundary
namespace Penney.BoundaryLaw
noncomputable section

abbrev Pair (n : ℕ) := W n × W n

def splitPair (k t : ℕ) : Edges k × Pair t ≃ Pair (k+(t+k)) :=
  let sh : Edges k × Pair t ≃ ((W k × W k) × W t) × ((W k × W k) × W t) :=
    { toFun := fun ⟨⟨a,b⟩,x,y⟩ => ((a,x),(b,y))
      invFun := fun ⟨⟨a,x⟩,b,y⟩ => ((a,b),(x,y))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  sh.trans (Equiv.prodCongr (encode k t) (encode k t))

def balancedAt {k} (E : Finset (Edges k)) (t : ℕ) : Finset (Pair (k+(t+k))) :=
  univ.filter (fun z => ones z.1 = ones z.2 ∧ ((splitPair k t).symm z).1 ∈ E)

theorem balancedAt_card {k t : ℕ} (E : Finset (Edges k)) (room : 2*k≤t) :
    (balancedAt E t).card = ∑ e ∈ E, (2*t).choose (k+(t+k)-edgeOnes e) := by
  classical
  let fiber (e : Edges k) := (univ : Finset (Pair t)).filter (fun u =>
    ones (encode k t (e.1,u.1)) = ones (encode k t (e.2,u.2)))
  have he : ∀ e, (fiber e).card = (2*t).choose (k+(t+k)-edgeOnes e) := fun e =>
    equal_at_edges e room
  simp_rw [← he]
  rw [← Finset.card_sigma]
  let regroup : Pair (k+(t+k)) ≃ (Σ _ : Edges k, Pair t) :=
    (splitPair k t).symm.trans (Equiv.sigmaEquivProd _ _).symm
  apply Finset.card_equiv regroup
  intro z
  obtain ⟨⟨e,u⟩,rfl⟩ := (splitPair k t).surjective z
  simp [balancedAt,regroup,fiber,splitPair,Equiv.sigmaEquivProd,and_comm]

def boundaryRatio {k} (E : Finset (Edges k)) (n : ℕ) : ℝ :=
  ((balancedAt E (n-2*k)).card:ℝ)/n.centralBinom

theorem boundary_ratio_limit {k} (E : Finset (Edges k)) :
    Tendsto (boundaryRatio E) atTop (𝓝 ((E.card:ℝ)*(1/2:ℝ)^(4*k))) := by
  let f (e : Edges k) (n : ℕ) :=
    ((2*n-edgeOnes e-(4*k-edgeOnes e)).choose (n-edgeOnes e):ℝ)/(2*n).choose n
  have hf (e : Edges k) : Tendsto (f e) atTop (𝓝 ((1/2:ℝ)^(4*k))) := by
    simpa [f,Nat.add_sub_of_le (edgeOnes_le e)] using
      boundary_balanced_limit (edgeOnes e) (4*k-edgeOnes e)
  have h := tendsto_finsetSum E fun e _ => hf e
  simp only [sum_const,nsmul_eq_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (4*k)] with n hn
  rw [boundaryRatio,balancedAt_card _ (by omega),Nat.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro e _
  have h₁ := edgeOnes_le e
  unfold f
  rw [Nat.centralBinom,show 2*n-edgeOnes e-(4*k-edgeOnes e)=2*(n-2*k) by omega,
    show k+(n-2*k+k)=n by omega]

theorem boundary_ratio_bound {k n} (E : Finset (Edges k)) (hn : 4*k≤n) (hp : 0<n) :
    boundaryRatio E n ≤ 2*((E.card:ℝ)*(1/2:ℝ)^(4*k)) := by
  let t := n-2*k
  have hr : 2*k≤t := by dsimp [t]; omega
  have len : n=t+2*k := by dsimp [t]; omega
  have factor : (4:ℝ)^n = 4^t * 2^(4*k) := by
    conv_lhs => rw [len,pow_add]
    congr 1
    calc
      (4:ℝ)^(2*k) = ((2:ℝ)^2)^(2*k) := by norm_num
      _ = 2^(4*k) := by rw [← pow_mul]; congr 1; omega
  have each (e : Edges k) :
      ((2*t).choose (k+(t+k)-edgeOnes e):ℝ)/n.centralBinom ≤ 2*((1/2:ℝ)^(4*k)) := by
    have h := relative_interior_bound (m:=t) (n:=n) (by omega) (by omega) (by omega)
      (k+(t+k)-edgeOnes e)
    unfold centralMass at h
    rw [div_div_eq_mul_div, factor] at h
    rw [one_div_pow]
    have hnpos : (0:ℝ)<n.centralBinom := by exact_mod_cast Nat.centralBinom_pos _
    have ht : (0:ℝ)<4^t := by positivity
    have hk : (0:ℝ)<2^(4*k) := by positivity
    have hh := (div_le_iff₀ hnpos).1 h
    rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ ht.ne'] at hh
    rw [mul_one_div,div_le_div_iff₀ hnpos hk]
    exact hh
  change ((balancedAt E t).card:ℝ)/n.centralBinom ≤ _
  rw [balancedAt_card _ hr,Nat.cast_sum,Finset.sum_div]
  calc
    _ ≤ ∑ _e ∈ E, 2*((1/2:ℝ)^(4*k)) := sum_le_sum (fun e _ => each e)
    _ = _ := by simp; ring
end
end Penney.BoundaryLaw
