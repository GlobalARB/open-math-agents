import Mathlib.Tactic

/-!
# The five-anchor pentastigm

A projective coordinate certificate for the fifteen-point extremal problem in Proof.md.
The six pairings of the ten sides are classical. See J. W. P. Hirschfeld,
*Projective Geometries over Finite Fields*, second edition, §7.1, Lemma 7.3.
The coordinate choices are the standard projective frame used there.
-/

namespace Erdos101.FiveAnchor
abbrev Pt := ℝ × ℝ × ℝ
def det (p q r : Pt) : ℝ :=
  p.1*(q.2.1*r.2.2-q.2.2*r.2.1)-p.2.1*(q.1*r.2.2-q.2.2*r.1)+p.2.2*(q.1*r.2.1-q.2.1*r.1)
def scale (t : ℝ) (p : Pt) : Pt := (t*p.1,t*p.2.1,t*p.2.2)
def cramer (a b c p : Pt) : Pt := (det p b c, det a p c, det a b p)
def diag (w p : Pt) : Pt :=
  (p.1*w.2.1*w.2.2,p.2.1*w.1*w.2.2,p.2.2*w.1*w.2.1)
def frame (a b c d p : Pt) : Pt := diag (cramer a b c d) (cramer a b c p)

set_option maxHeartbeats 3000000 in
theorem cramer_det (a b c p q r : Pt) : det (cramer a b c p) (cramer a b c q) (cramer a b c r) =
    (det a b c)^2 * det p q r := by
  dsimp [cramer, det]
  ring

theorem diag_det (w p q r : Pt) : det (diag w p) (diag w q) (diag w r) =
    (w.1*w.2.1*w.2.2)^2 * det p q r := by
  dsimp [diag,det]
  ring

theorem preserves_incidence (a b c d p q r : Pt)
    (h : det a b c ≠ 0 ∧ det d b c ≠ 0 ∧ det a d c ≠ 0 ∧ det a b d ≠ 0) :
    det (frame a b c d p) (frame a b c d q) (frame a b c d r) = 0 ↔ det p q r = 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  unfold frame
  rw [diag_det,cramer_det]
  simp [cramer,h0,h1,h2,h3]

private lemma det_repeated1 (a b : Pt) : det a a b = 0 := by dsimp [det]; ring
private lemma det_repeated2 (a b : Pt) : det a b a = 0 := by dsimp [det]; ring
private lemma det_repeated3 (a b : Pt) : det a b b = 0 := by dsimp [det]; ring

theorem four_images (a b c d : Pt) :
    let D := det a b c
    let w := cramer a b c d
    frame a b c d a = scale (D*w.2.1*w.2.2) (1,0,0) ∧
    frame a b c d b = scale (D*w.1*w.2.2) (0,1,0) ∧
    frame a b c d c = scale (D*w.1*w.2.1) (0,0,1) ∧
    frame a b c d d = scale (w.1*w.2.1*w.2.2) (1,1,1) := by
  simp [frame,diag,cramer,scale,det_repeated1,det_repeated2,det_repeated3,mul_comm,mul_left_comm]

theorem fifth_image (a b c d e : Pt) (h : det a b e ≠ 0 ∧ det d b c ≠ 0 ∧ det a d c ≠ 0) :
    let q := frame a b c d e
    q.2.2 ≠ 0 ∧ q = scale q.2.2 (q.1/q.2.2,q.2.1/q.2.2,1) := by
  obtain ⟨h0,h1,h2⟩ := h
  dsimp
  have hn : (frame a b c d e).2.2 ≠ 0 := by simp [frame,diag,cramer,h0,h1,h2]
  refine ⟨hn, ?_⟩
  apply Prod.ext
  · dsimp [scale]; field_simp
  · apply Prod.ext
    · dsimp [scale]; field_simp
    · simp [scale]
def point (u v : ℝ) (i : Fin 10) : Pt :=
  match i.val with
  | 0 => (-1,-1,0)
  | 1 => (0,u - v,u - 1)
  | 2 => (-v,-v,-1)
  | 3 => (u - 1,v - 1,0)
  | 4 => (0,-v,-1)
  | 5 => (1,0,1)
  | 6 => (u,v,u)
  | 7 => (-u,-v,-v)
  | 8 => (u,1,1)
  | 9 => (u,0,1)
  | _ => (0,0,0)
def quad (i : Fin 25) : Fin 10 × Fin 10 × Fin 10 × Fin 10 :=
  match i.val with
  | 0 => (0, 1, 5, 7)
  | 1 => (0, 1, 5, 8)
  | 2 => (0, 1, 6, 8)
  | 3 => (0, 1, 6, 9)
  | 4 => (0, 1, 7, 9)
  | 5 => (0, 4, 5, 7)
  | 6 => (0, 4, 5, 8)
  | 7 => (0, 4, 6, 8)
  | 8 => (0, 4, 6, 9)
  | 9 => (0, 4, 7, 9)
  | 10 => (1, 2, 5, 7)
  | 11 => (1, 2, 5, 8)
  | 12 => (1, 2, 6, 8)
  | 13 => (1, 2, 6, 9)
  | 14 => (1, 2, 7, 9)
  | 15 => (2, 3, 5, 7)
  | 16 => (2, 3, 5, 8)
  | 17 => (2, 3, 6, 8)
  | 18 => (2, 3, 6, 9)
  | 19 => (2, 3, 7, 9)
  | 20 => (3, 4, 5, 7)
  | 21 => (3, 4, 5, 8)
  | 22 => (3, 4, 6, 8)
  | 23 => (3, 4, 6, 9)
  | 24 => (3, 4, 7, 9)
  | _ => (0,0,0,0)
def hit (u v : ℝ) (i : Fin 25) : Prop :=
  let w := quad i
  let p := point u v w.1
  let q := point u v w.2.1
  det p q (point u v w.2.2.1) = 0 ∧ det p q (point u v w.2.2.2) = 0
def pencil (u v : ℝ) (i : Fin 25) : Prop :=
  match i.val with
  | 0 => 3*u = 2 ∧ 3*v = 1
  | 1 => u = 2 ∧ v = 3
  | 2 => 2*u = 1 ∧ 4*v = 3
  | 3 => 2*u = 1 ∧ 4*v = 1
  | 4 => u = 1-v ∧ v^2-3*v+1=0
  | 5 => u = -2 ∧ v = -1
  | 6 => u = 2 ∧ v = -1
  | 7 => u = 1-v ∧ v^2+v-1=0
  | 8 => u = 2 ∧ v = -2
  | 9 => u = -2 ∧ v = 2
  | 10 => 3*u = -1 ∧ 3*v = 1
  | 11 => u = v-1 ∧ v^2-3*v+1=0
  | 12 => 2*u = -1 ∧ 4*v = 1
  | 13 => 2*u = 3 ∧ 4*v = 3
  | 14 => u = -3 ∧ v = 3
  | 15 => u = -3 ∧ v = -1
  | 16 => 2*u = 3 ∧ v = 2
  | 17 => 2*u = -1 ∧ v = -2
  | 18 => u = v+1 ∧ v^2+v-1=0
  | 19 => 3*u = -1 ∧ v = -1
  | 20 => u = v-1 ∧ v^2-v-1=0
  | 21 => 2*u = 1 ∧ v = 2
  | 22 => 2*u = 1 ∧ 3*v = 2
  | 23 => u = 2 ∧ 3*v = 2
  | 24 => 3*u = 2 ∧ v = 2
  | _ => False
private def condition (u v : ℝ) (i : Fin 25) : Prop :=
  match i.val with
  | 0 => 2*u - v - 1 = 0 ∧ u + v - 1 = 0
  | 1 => 2*u - v - 1 = 0 ∧ u^2 - u - v + 1 = 0
  | 2 => 2*u - 1 = 0 ∧ u^2 - u - v + 1 = 0
  | 3 => 2*u - 1 = 0 ∧ u^2 - v = 0
  | 4 => u + v - 1 = 0 ∧ u^2 - v = 0
  | 5 => v + 1 = 0 ∧ u + v^2 - v = 0
  | 6 => v + 1 = 0 ∧ u + v - 1 = 0
  | 7 => u*v + u - v = 0 ∧ u + v - 1 = 0
  | 8 => u*v + u - v = 0 ∧ u + v = 0
  | 9 => u + v^2 - v = 0 ∧ u + v = 0
  | 10 => 2*u*v - u - v^2 = 0 ∧ u + v = 0
  | 11 => 2*u*v - u - v^2 = 0 ∧ u^2 - v = 0
  | 12 => 2*u*v - u - v = 0 ∧ u^2 - v = 0
  | 13 => 2*u*v - u - v = 0 ∧ u^2*v - u^2 + u*v - v^2 = 0
  | 14 => u + v = 0 ∧ u^2*v - u^2 + u*v - v^2 = 0
  | 15 => u*v - v^2 + v - 1 = 0 ∧ v + 1 = 0
  | 16 => u*v - v^2 + v - 1 = 0 ∧ 2*u - v - 1 = 0
  | 17 => u*v - 1 = 0 ∧ 2*u - v - 1 = 0
  | 18 => u*v - 1 = 0 ∧ 2*u*v - u - v^2 = 0
  | 19 => v + 1 = 0 ∧ 2*u*v - u - v^2 = 0
  | 20 => u*v - 1 = 0 ∧ u*v + u - v = 0
  | 21 => u*v - 1 = 0 ∧ 2*u - 1 = 0
  | 22 => u^2*v - u*v - u + v = 0 ∧ 2*u - 1 = 0
  | 23 => u^2*v - u*v - u + v = 0 ∧ 2*u*v - u - v = 0
  | 24 => u*v + u - v = 0 ∧ 2*u*v - u - v = 0
  | _ => False

def nondegenerate (u v : ℝ) : Prop := u ≠ 0 ∧ v ≠ 0 ∧ u ≠ 1 ∧ v ≠ 1 ∧ u ≠ v
set_option maxHeartbeats 12000000 in
private theorem from_hit {u v : ℝ} (h : nondegenerate u v) :
    ∀ i, hit u v i → condition u v i := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  intro i
  fin_cases i <;> simp [hit,quad,point,det,condition] <;> grind

set_option maxHeartbeats 20000000 in
theorem pencil_iff (u v : ℝ) (hn : nondegenerate u v) (i : Fin 25) : hit u v i ↔ pencil u v i := by
  constructor
  · intro hi
    have h := from_hit hn i hi
    obtain ⟨h0,h1,h2,h3,h4⟩ := hn
    fin_cases i <;> norm_num [condition,pencil] at h ⊢ <;> grind
  · intro h
    obtain ⟨h0,h1,h2,h3,h4⟩ := hn
    fin_cases i <;> norm_num [hit,quad,point,det,pencil] at h ⊢ <;> grind
def anchor (u v : ℝ) (i : Fin 5) : Pt :=
  match i.val with
  | 0 => (1,0,0)
  | 1 => (0,1,0)
  | 2 => (0,0,1)
  | 3 => (1,1,1)
  | _ => (u,v,1)

@[simp] private theorem anchor0 (u v : ℝ) : anchor u v 0 = (1,0,0) := rfl
@[simp] private theorem anchor1 (u v : ℝ) : anchor u v 1 = (0,1,0) := rfl
@[simp] private theorem anchor2 (u v : ℝ) : anchor u v 2 = (0,0,1) := rfl
@[simp] private theorem anchor3 (u v : ℝ) : anchor u v 3 = (1,1,1) := rfl
@[simp] private theorem anchor4 (u v : ℝ) : anchor u v 4 = (u,v,1) := rfl
/-- Projective frame coordinates after relabeling the five anchors via i ↦ a*i+b
in ℤ/5. The determinant ratios are Cramer coordinates divided by the
coordinates of the fourth frame point, followed by normalization to z=1. -/
noncomputable def reframe (u v : ℝ) (a b : Fin 5) : ℝ × ℝ :=
  let p := fun (t : Fin 5) => anchor u v (a*t+b)
  let base := det (p 0) (p 1) (p 3)
  let scale := det (p 0) (p 1) (p 4)
  (det (p 4) (p 1) (p 2) * base / (det (p 3) (p 1) (p 2) * scale),
   det (p 0) (p 4) (p 2) * base / (det (p 0) (p 3) (p 2) * scale))
def normal (q : ℝ × ℝ) : Prop := (q.1 = 2 ∧ q.2 = 3) ∨
  (q.1^2 = q.1+1 ∧ q.2 = q.1+1)
set_option maxHeartbeats 2000000 in
theorem normal_form (u v : ℝ) (hn : nondegenerate u v) (i : Fin 25) (h : pencil u v i) :
    ∃ a b : Fin 5, a ≠ 0 ∧ normal (reframe u v a b) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases i
  · refine ⟨2,1,by decide, ?_⟩
    left
    simp only [reframe, show (2 * 0 + 1 : Fin 5) = 1 from rfl, show (2 * 1 + 1 : Fin 5) = 3 from rfl, show (2 * 2 + 1 : Fin 5) = 0 from rfl, show (2 * 3 + 1 : Fin 5) = 2 from rfl, show (2 * 4 + 1 : Fin 5) = 4 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨1,0,by decide, ?_⟩
    left
    simp only [reframe, show (1 * 0 + 0 : Fin 5) = 0 from rfl, show (1 * 1 + 0 : Fin 5) = 1 from rfl, show (1 * 2 + 0 : Fin 5) = 2 from rfl, show (1 * 3 + 0 : Fin 5) = 3 from rfl, show (1 * 4 + 0 : Fin 5) = 4 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨4,4,by decide, ?_⟩
    left
    simp only [reframe, show (4 * 0 + 4 : Fin 5) = 4 from rfl, show (4 * 1 + 4 : Fin 5) = 3 from rfl, show (4 * 2 + 4 : Fin 5) = 2 from rfl, show (4 * 3 + 4 : Fin 5) = 1 from rfl, show (4 * 4 + 4 : Fin 5) = 0 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨3,3,by decide, ?_⟩
    left
    simp only [reframe, show (3 * 0 + 3 : Fin 5) = 3 from rfl, show (3 * 1 + 3 : Fin 5) = 1 from rfl, show (3 * 2 + 3 : Fin 5) = 4 from rfl, show (3 * 3 + 3 : Fin 5) = 2 from rfl, show (3 * 4 + 3 : Fin 5) = 0 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨1,4,by decide, ?_⟩
    right
    simp only [reframe, show (1 * 0 + 4 : Fin 5) = 4 from rfl, show (1 * 1 + 4 : Fin 5) = 0 from rfl, show (1 * 2 + 4 : Fin 5) = 1 from rfl, show (1 * 3 + 4 : Fin 5) = 2 from rfl, show (1 * 4 + 4 : Fin 5) = 3 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨4,3,by decide, ?_⟩
    left
    simp only [reframe, show (4 * 0 + 3 : Fin 5) = 3 from rfl, show (4 * 1 + 3 : Fin 5) = 2 from rfl, show (4 * 2 + 3 : Fin 5) = 1 from rfl, show (4 * 3 + 3 : Fin 5) = 0 from rfl, show (4 * 4 + 3 : Fin 5) = 4 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨3,2,by decide, ?_⟩
    left
    simp only [reframe, show (3 * 0 + 2 : Fin 5) = 2 from rfl, show (3 * 1 + 2 : Fin 5) = 0 from rfl, show (3 * 2 + 2 : Fin 5) = 3 from rfl, show (3 * 3 + 2 : Fin 5) = 1 from rfl, show (3 * 4 + 2 : Fin 5) = 4 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨1,3,by decide, ?_⟩
    right
    simp only [reframe, show (1 * 0 + 3 : Fin 5) = 3 from rfl, show (1 * 1 + 3 : Fin 5) = 4 from rfl, show (1 * 2 + 3 : Fin 5) = 0 from rfl, show (1 * 3 + 3 : Fin 5) = 1 from rfl, show (1 * 4 + 3 : Fin 5) = 2 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨2,0,by decide, ?_⟩
    left
    simp only [reframe, show (2 * 0 + 0 : Fin 5) = 0 from rfl, show (2 * 1 + 0 : Fin 5) = 2 from rfl, show (2 * 2 + 0 : Fin 5) = 4 from rfl, show (2 * 3 + 0 : Fin 5) = 1 from rfl, show (2 * 4 + 0 : Fin 5) = 3 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨1,4,by decide, ?_⟩
    left
    simp only [reframe, show (1 * 0 + 4 : Fin 5) = 4 from rfl, show (1 * 1 + 4 : Fin 5) = 0 from rfl, show (1 * 2 + 4 : Fin 5) = 1 from rfl, show (1 * 3 + 4 : Fin 5) = 2 from rfl, show (1 * 4 + 4 : Fin 5) = 3 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨3,4,by decide, ?_⟩
    left
    simp only [reframe, show (3 * 0 + 4 : Fin 5) = 4 from rfl, show (3 * 1 + 4 : Fin 5) = 2 from rfl, show (3 * 2 + 4 : Fin 5) = 0 from rfl, show (3 * 3 + 4 : Fin 5) = 3 from rfl, show (3 * 4 + 4 : Fin 5) = 1 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨1,0,by decide, ?_⟩
    right
    simp only [reframe, show (1 * 0 + 0 : Fin 5) = 0 from rfl, show (1 * 1 + 0 : Fin 5) = 1 from rfl, show (1 * 2 + 0 : Fin 5) = 2 from rfl, show (1 * 3 + 0 : Fin 5) = 3 from rfl, show (1 * 4 + 0 : Fin 5) = 4 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨2,2,by decide, ?_⟩
    left
    simp only [reframe, show (2 * 0 + 2 : Fin 5) = 2 from rfl, show (2 * 1 + 2 : Fin 5) = 4 from rfl, show (2 * 2 + 2 : Fin 5) = 1 from rfl, show (2 * 3 + 2 : Fin 5) = 3 from rfl, show (2 * 4 + 2 : Fin 5) = 0 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨1,1,by decide, ?_⟩
    left
    simp only [reframe, show (1 * 0 + 1 : Fin 5) = 1 from rfl, show (1 * 1 + 1 : Fin 5) = 2 from rfl, show (1 * 2 + 1 : Fin 5) = 3 from rfl, show (1 * 3 + 1 : Fin 5) = 4 from rfl, show (1 * 4 + 1 : Fin 5) = 0 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨4,0,by decide, ?_⟩
    left
    simp only [reframe, show (4 * 0 + 0 : Fin 5) = 0 from rfl, show (4 * 1 + 0 : Fin 5) = 4 from rfl, show (4 * 2 + 0 : Fin 5) = 3 from rfl, show (4 * 3 + 0 : Fin 5) = 2 from rfl, show (4 * 4 + 0 : Fin 5) = 1 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨1,2,by decide, ?_⟩
    left
    simp only [reframe, show (1 * 0 + 2 : Fin 5) = 2 from rfl, show (1 * 1 + 2 : Fin 5) = 3 from rfl, show (1 * 2 + 2 : Fin 5) = 4 from rfl, show (1 * 3 + 2 : Fin 5) = 0 from rfl, show (1 * 4 + 2 : Fin 5) = 1 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨4,1,by decide, ?_⟩
    left
    simp only [reframe, show (4 * 0 + 1 : Fin 5) = 1 from rfl, show (4 * 1 + 1 : Fin 5) = 0 from rfl, show (4 * 2 + 1 : Fin 5) = 4 from rfl, show (4 * 3 + 1 : Fin 5) = 3 from rfl, show (4 * 4 + 1 : Fin 5) = 2 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨3,0,by decide, ?_⟩
    left
    simp only [reframe, show (3 * 0 + 0 : Fin 5) = 0 from rfl, show (3 * 1 + 0 : Fin 5) = 3 from rfl, show (3 * 2 + 0 : Fin 5) = 1 from rfl, show (3 * 3 + 0 : Fin 5) = 4 from rfl, show (3 * 4 + 0 : Fin 5) = 2 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨1,1,by decide, ?_⟩
    right
    simp only [reframe, show (1 * 0 + 1 : Fin 5) = 1 from rfl, show (1 * 1 + 1 : Fin 5) = 2 from rfl, show (1 * 2 + 1 : Fin 5) = 3 from rfl, show (1 * 3 + 1 : Fin 5) = 4 from rfl, show (1 * 4 + 1 : Fin 5) = 0 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨2,3,by decide, ?_⟩
    left
    simp only [reframe, show (2 * 0 + 3 : Fin 5) = 3 from rfl, show (2 * 1 + 3 : Fin 5) = 0 from rfl, show (2 * 2 + 3 : Fin 5) = 2 from rfl, show (2 * 3 + 3 : Fin 5) = 4 from rfl, show (2 * 4 + 3 : Fin 5) = 1 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨1,2,by decide, ?_⟩
    right
    simp only [reframe, show (1 * 0 + 2 : Fin 5) = 2 from rfl, show (1 * 1 + 2 : Fin 5) = 3 from rfl, show (1 * 2 + 2 : Fin 5) = 4 from rfl, show (1 * 3 + 2 : Fin 5) = 0 from rfl, show (1 * 4 + 2 : Fin 5) = 1 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨2,4,by decide, ?_⟩
    left
    simp only [reframe, show (2 * 0 + 4 : Fin 5) = 4 from rfl, show (2 * 1 + 4 : Fin 5) = 1 from rfl, show (2 * 2 + 4 : Fin 5) = 3 from rfl, show (2 * 3 + 4 : Fin 5) = 0 from rfl, show (2 * 4 + 4 : Fin 5) = 2 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨1,3,by decide, ?_⟩
    left
    simp only [reframe, show (1 * 0 + 3 : Fin 5) = 3 from rfl, show (1 * 1 + 3 : Fin 5) = 4 from rfl, show (1 * 2 + 3 : Fin 5) = 0 from rfl, show (1 * 3 + 3 : Fin 5) = 1 from rfl, show (1 * 4 + 3 : Fin 5) = 2 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨4,2,by decide, ?_⟩
    left
    simp only [reframe, show (4 * 0 + 2 : Fin 5) = 2 from rfl, show (4 * 1 + 2 : Fin 5) = 1 from rfl, show (4 * 2 + 2 : Fin 5) = 0 from rfl, show (4 * 3 + 2 : Fin 5) = 4 from rfl, show (4 * 4 + 2 : Fin 5) = 3 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
  · refine ⟨3,1,by decide, ?_⟩
    left
    simp only [reframe, show (3 * 0 + 1 : Fin 5) = 1 from rfl, show (3 * 1 + 1 : Fin 5) = 4 from rfl, show (3 * 2 + 1 : Fin 5) = 2 from rfl, show (3 * 3 + 1 : Fin 5) = 0 from rfl, show (3 * 4 + 1 : Fin 5) = 3 from rfl]
    norm_num [det, pencil, Fin.reduceFinMk] at h ⊢
    constructor <;> (try field_simp) <;> grind
theorem swap_conjugates {t : ℝ} (h : t^2=t+1) :
    reframe t (t+1) 2 2 = (1-t,2-t) := by
  simp only [reframe, show (2 * 0 + 2 : Fin 5) = 2 from rfl, show (2 * 1 + 2 : Fin 5) = 4 from rfl, show (2 * 2 + 2 : Fin 5) = 1 from rfl, show (2 * 3 + 2 : Fin 5) = 3 from rfl, show (2 * 4 + 2 : Fin 5) = 0 from rfl]
  norm_num [det,Fin.reduceFinMk]
  constructor <;> (try field_simp) <;> grind
def sides (i : Fin 10) : Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  match i.val with
  | 0 => (0, 1, 2, 3)
  | 1 => (1, 2, 3, 4)
  | 2 => (2, 3, 4, 0)
  | 3 => (3, 4, 0, 1)
  | 4 => (4, 0, 1, 2)
  | 5 => (0, 2, 1, 3)
  | 6 => (1, 3, 2, 4)
  | 7 => (2, 4, 3, 0)
  | 8 => (3, 0, 4, 1)
  | 9 => (4, 1, 0, 2)
  | _ => (0,0,0,0)
def onSides (u v : ℝ) (i : Fin 10) (p : Pt) : Prop :=
  let e := sides i
  det (anchor u v e.1) (anchor u v e.2.1) p = 0 ∧
    det (anchor u v e.2.2.1) (anchor u v e.2.2.2) p = 0
set_option maxHeartbeats 2500000 in
theorem intersection_directions (u v : ℝ) (hn : nondegenerate u v) (i : Fin 10) (p : Pt) :
    onSides u v i p ↔ ∃ t : ℝ, p = scale t (point u v i) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  constructor
  · intro h
    obtain ⟨x,y,z⟩ := p
    fin_cases i
    · refine ⟨-x, ?_⟩
      norm_num [scale,point,onSides,sides,det] at h ⊢
      repeat' apply And.intro
      all_goals (try field_simp) <;> grind
    · refine ⟨z/(u-1), ?_⟩
      norm_num [scale,point,onSides,sides,det] at h ⊢
      repeat' apply And.intro
      all_goals (try field_simp) <;> grind
    · refine ⟨-z, ?_⟩
      norm_num [scale,point,onSides,sides,det] at h ⊢
      repeat' apply And.intro
      all_goals (try field_simp) <;> grind
    · refine ⟨x/(u-1), ?_⟩
      norm_num [scale,point,onSides,sides,det] at h ⊢
      repeat' apply And.intro
      all_goals (try field_simp) <;> grind
    · refine ⟨-z, ?_⟩
      norm_num [scale,point,onSides,sides,det] at h ⊢
      repeat' apply And.intro
      all_goals (try field_simp) <;> grind
    · refine ⟨z, ?_⟩
      norm_num [scale,point,onSides,sides,det] at h ⊢
      repeat' apply And.intro
      all_goals (try field_simp) <;> grind
    · refine ⟨z/u, ?_⟩
      norm_num [scale,point,onSides,sides,det] at h ⊢
      repeat' apply And.intro
      all_goals (try field_simp) <;> grind
    · refine ⟨z/(-v), ?_⟩
      norm_num [scale,point,onSides,sides,det] at h ⊢
      repeat' apply And.intro
      all_goals (try field_simp) <;> grind
    · refine ⟨z, ?_⟩
      norm_num [scale,point,onSides,sides,det] at h ⊢
      repeat' apply And.intro
      all_goals (try field_simp) <;> grind
    · refine ⟨z, ?_⟩
      norm_num [scale,point,onSides,sides,det] at h ⊢
      repeat' apply And.intro
      all_goals (try field_simp) <;> grind
  · rintro ⟨t,rfl⟩
    fin_cases i <;> norm_num [onSides,sides,scale,point,det] <;> ring
theorem point_nonzero (u v : ℝ) (hn : nondegenerate u v) (i : Fin 10) :
    point u v i ≠ (0,0,0) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases i <;> norm_num [point] <;> grind
/-- In the normalized ten-point model all exceptional quadruples have
one of the two projective normal forms. -/
theorem normal_form_of_hit (u v : ℝ) (hn : nondegenerate u v) (i : Fin 25) (hi : hit u v i) :
    ∃ a b : Fin 5, a ≠ 0 ∧ normal (reframe u v a b) :=
  normal_form u v hn i ((pencil_iff u v hn i).mp hi)

set_option maxHeartbeats 1500000 in
private theorem row0 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 0) (j : Fin 25) (hj : 0 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row1 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 1) (j : Fin 25) (hj : 1 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row2 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 2) (j : Fin 25) (hj : 2 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row3 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 3) (j : Fin 25) (hj : 3 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row4 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 4) (j : Fin 25) (hj : 4 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row5 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 5) (j : Fin 25) (hj : 5 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row6 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 6) (j : Fin 25) (hj : 6 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row7 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 7) (j : Fin 25) (hj : 7 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row8 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 8) (j : Fin 25) (hj : 8 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row9 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 9) (j : Fin 25) (hj : 9 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row10 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 10) (j : Fin 25) (hj : 10 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row11 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 11) (j : Fin 25) (hj : 11 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row12 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 12) (j : Fin 25) (hj : 12 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row13 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 13) (j : Fin 25) (hj : 13 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row14 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 14) (j : Fin 25) (hj : 14 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row15 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 15) (j : Fin 25) (hj : 15 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row16 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 16) (j : Fin 25) (hj : 16 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row17 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 17) (j : Fin 25) (hj : 17 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row18 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 18) (j : Fin 25) (hj : 18 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row19 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 19) (j : Fin 25) (hj : 19 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row20 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 20) (j : Fin 25) (hj : 20 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row21 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 21) (j : Fin 25) (hj : 21 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row22 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 22) (j : Fin 25) (hj : 22 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

set_option maxHeartbeats 1500000 in
private theorem row23 {u v : ℝ} (hn : nondegenerate u v)
    (ha : condition u v 23) (j : Fin 25) (hj : 23 < j) (hb : condition u v j) : False := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  fin_cases j <;> norm_num [condition] at ha hb hj <;> grind

theorem at_most_one {u v : ℝ} (hn : nondegenerate u v) {i j : Fin 25}
    (hi : hit u v i) (hj : hit u v j) : i = j := by
  have order {a b : Fin 25} (hab : a < b) (ha : condition u v a) (hb : condition u v b) : False := by
    fin_cases a
    · exact row0 hn ha b hab hb
    · exact row1 hn ha b hab hb
    · exact row2 hn ha b hab hb
    · exact row3 hn ha b hab hb
    · exact row4 hn ha b hab hb
    · exact row5 hn ha b hab hb
    · exact row6 hn ha b hab hb
    · exact row7 hn ha b hab hb
    · exact row8 hn ha b hab hb
    · exact row9 hn ha b hab hb
    · exact row10 hn ha b hab hb
    · exact row11 hn ha b hab hb
    · exact row12 hn ha b hab hb
    · exact row13 hn ha b hab hb
    · exact row14 hn ha b hab hb
    · exact row15 hn ha b hab hb
    · exact row16 hn ha b hab hb
    · exact row17 hn ha b hab hb
    · exact row18 hn ha b hab hb
    · exact row19 hn ha b hab hb
    · exact row20 hn ha b hab hb
    · exact row21 hn ha b hab hb
    · exact row22 hn ha b hab hb
    · exact row23 hn ha b hab hb
    · change 24 < b.val at hab
      omega
  rcases lt_trichotomy i j with h|h|h
  · exact (order h (from_hit hn i hi) (from_hit hn j hj)).elim
  · exact h
  · exact (order h (from_hit hn j hj) (from_hit hn i hi)).elim
end Erdos101.FiveAnchor

namespace Erdos101.FiveAnchor.Petersen
/-- Lexicographically index the ten edges of a complete graph on five anchors, and
then the fifteen unordered pairs of disjoint edges. The fifteen bits select
discarded intersections. A perfect matching discards one of the three choices
at every anchor pair. -/
def isMatching (s : Fin 15 → Bool) : Prop :=
  ((s 0 = true ∧ s 1 = false ∧ s 2 = false) ∨ (s 0 = false ∧ s 1 = true ∧ s 2 = false) ∨ (s 0 = false ∧ s 1 = false ∧ s 2 = true)) ∧
  ((s 3 = true ∧ s 4 = false ∧ s 5 = false) ∨ (s 3 = false ∧ s 4 = true ∧ s 5 = false) ∨ (s 3 = false ∧ s 4 = false ∧ s 5 = true)) ∧
  ((s 6 = true ∧ s 7 = false ∧ s 8 = false) ∨ (s 6 = false ∧ s 7 = true ∧ s 8 = false) ∨ (s 6 = false ∧ s 7 = false ∧ s 8 = true)) ∧
  ((s 9 = true ∧ s 10 = false ∧ s 11 = false) ∨ (s 9 = false ∧ s 10 = true ∧ s 11 = false) ∨ (s 9 = false ∧ s 10 = false ∧ s 11 = true)) ∧
  ((s 6 = true ∧ s 9 = false ∧ s 12 = false) ∨ (s 6 = false ∧ s 9 = true ∧ s 12 = false) ∨ (s 6 = false ∧ s 9 = false ∧ s 12 = true)) ∧
  ((s 3 = true ∧ s 10 = false ∧ s 13 = false) ∨ (s 3 = false ∧ s 10 = true ∧ s 13 = false) ∨ (s 3 = false ∧ s 10 = false ∧ s 13 = true)) ∧
  ((s 4 = true ∧ s 7 = false ∧ s 14 = false) ∨ (s 4 = false ∧ s 7 = true ∧ s 14 = false) ∨ (s 4 = false ∧ s 7 = false ∧ s 14 = true)) ∧
  ((s 0 = true ∧ s 11 = false ∧ s 14 = false) ∨ (s 0 = false ∧ s 11 = true ∧ s 14 = false) ∨ (s 0 = false ∧ s 11 = false ∧ s 14 = true)) ∧
  ((s 1 = true ∧ s 8 = false ∧ s 13 = false) ∨ (s 1 = false ∧ s 8 = true ∧ s 13 = false) ∨ (s 1 = false ∧ s 8 = false ∧ s 13 = true)) ∧
  ((s 2 = true ∧ s 5 = false ∧ s 12 = false) ∨ (s 2 = false ∧ s 5 = true ∧ s 12 = false) ∨ (s 2 = false ∧ s 5 = false ∧ s 12 = true))
def mask (s : Fin 15 → Bool) (n : Nat) : Prop := ∀ j, s j = n.testBit j.val
theorem exact_matchings (s : Fin 15 → Bool) (h : isMatching s) :
    mask s 5393 ∨ mask s 8865 ∨ mask s 6282 ∨ mask s 17506 ∨ mask s 17164 ∨ mask s 10324 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rcases h0 with ⟨q0_0_0, q0_0_1, q0_0_2⟩ | ⟨q0_1_0, q0_1_1, q0_1_2⟩ | ⟨q0_2_0, q0_2_1, q0_2_2⟩
  · rcases h7 with ⟨q7_0_0, q7_0_11, q7_0_14⟩ | ⟨q7_11_0, q7_11_11, q7_11_14⟩ | ⟨q7_14_0, q7_14_11, q7_14_14⟩
    · rcases h3 with ⟨q3_9_9, q3_9_10, q3_9_11⟩ | ⟨q3_10_9, q3_10_10, q3_10_11⟩ | ⟨q3_11_9, q3_11_10, q3_11_11⟩
      · rcases h4 with ⟨q4_6_6, q4_6_9, q4_6_12⟩ | ⟨q4_9_6, q4_9_9, q4_9_12⟩ | ⟨q4_12_6, q4_12_9, q4_12_12⟩
        · grind only
        · rcases h9 with ⟨q9_2_2, q9_2_5, q9_2_12⟩ | ⟨q9_5_2, q9_5_5, q9_5_12⟩ | ⟨q9_12_2, q9_12_5, q9_12_12⟩
          · grind only
          · rcases h1 with ⟨q1_3_3, q1_3_4, q1_3_5⟩ | ⟨q1_4_3, q1_4_4, q1_4_5⟩ | ⟨q1_5_3, q1_5_4, q1_5_5⟩
            · grind only
            · grind only
            · rcases h5 with ⟨q5_3_3, q5_3_10, q5_3_13⟩ | ⟨q5_10_3, q5_10_10, q5_10_13⟩ | ⟨q5_13_3, q5_13_10, q5_13_13⟩
              · grind only
              · grind only
              · rcases h8 with ⟨q8_1_1, q8_1_8, q8_1_13⟩ | ⟨q8_8_1, q8_8_8, q8_8_13⟩ | ⟨q8_13_1, q8_13_8, q8_13_13⟩
                · grind only
                · grind only
                · rcases h2 with ⟨q2_6_6, q2_6_7, q2_6_8⟩ | ⟨q2_7_6, q2_7_7, q2_7_8⟩ | ⟨q2_8_6, q2_8_7, q2_8_8⟩
                  · grind only
                  · right
                    left
                    intro t
                    fin_cases t <;> assumption
                  · grind only
          · grind only
        · grind only
      · rcases h5 with ⟨q5_3_3, q5_3_10, q5_3_13⟩ | ⟨q5_10_3, q5_10_10, q5_10_13⟩ | ⟨q5_13_3, q5_13_10, q5_13_13⟩
        · grind only
        · rcases h8 with ⟨q8_1_1, q8_1_8, q8_1_13⟩ | ⟨q8_8_1, q8_8_8, q8_8_13⟩ | ⟨q8_13_1, q8_13_8, q8_13_13⟩
          · grind only
          · rcases h2 with ⟨q2_6_6, q2_6_7, q2_6_8⟩ | ⟨q2_7_6, q2_7_7, q2_7_8⟩ | ⟨q2_8_6, q2_8_7, q2_8_8⟩
            · grind only
            · grind only
            · rcases h4 with ⟨q4_6_6, q4_6_9, q4_6_12⟩ | ⟨q4_9_6, q4_9_9, q4_9_12⟩ | ⟨q4_12_6, q4_12_9, q4_12_12⟩
              · grind only
              · grind only
              · rcases h6 with ⟨q6_4_4, q6_4_7, q6_4_14⟩ | ⟨q6_7_4, q6_7_7, q6_7_14⟩ | ⟨q6_14_4, q6_14_7, q6_14_14⟩
                · rcases h1 with ⟨q1_3_3, q1_3_4, q1_3_5⟩ | ⟨q1_4_3, q1_4_4, q1_4_5⟩ | ⟨q1_5_3, q1_5_4, q1_5_5⟩
                  · grind only
                  · left
                    intro t
                    fin_cases t <;> assumption
                  · grind only
                · grind only
                · grind only
          · grind only
        · grind only
      · grind only
    · grind only
    · grind only
  · rcases h8 with ⟨q8_1_1, q8_1_8, q8_1_13⟩ | ⟨q8_8_1, q8_8_8, q8_8_13⟩ | ⟨q8_13_1, q8_13_8, q8_13_13⟩
    · rcases h2 with ⟨q2_6_6, q2_6_7, q2_6_8⟩ | ⟨q2_7_6, q2_7_7, q2_7_8⟩ | ⟨q2_8_6, q2_8_7, q2_8_8⟩
      · rcases h4 with ⟨q4_6_6, q4_6_9, q4_6_12⟩ | ⟨q4_9_6, q4_9_9, q4_9_12⟩ | ⟨q4_12_6, q4_12_9, q4_12_12⟩
        · rcases h9 with ⟨q9_2_2, q9_2_5, q9_2_12⟩ | ⟨q9_5_2, q9_5_5, q9_5_12⟩ | ⟨q9_12_2, q9_12_5, q9_12_12⟩
          · grind only
          · rcases h1 with ⟨q1_3_3, q1_3_4, q1_3_5⟩ | ⟨q1_4_3, q1_4_4, q1_4_5⟩ | ⟨q1_5_3, q1_5_4, q1_5_5⟩
            · grind only
            · grind only
            · rcases h5 with ⟨q5_3_3, q5_3_10, q5_3_13⟩ | ⟨q5_10_3, q5_10_10, q5_10_13⟩ | ⟨q5_13_3, q5_13_10, q5_13_13⟩
              · grind only
              · rcases h3 with ⟨q3_9_9, q3_9_10, q3_9_11⟩ | ⟨q3_10_9, q3_10_10, q3_10_11⟩ | ⟨q3_11_9, q3_11_10, q3_11_11⟩
                · grind only
                · rcases h6 with ⟨q6_4_4, q6_4_7, q6_4_14⟩ | ⟨q6_7_4, q6_7_7, q6_7_14⟩ | ⟨q6_14_4, q6_14_7, q6_14_14⟩
                  · grind only
                  · grind only
                  · right
                    right
                    right
                    left
                    intro t
                    fin_cases t <;> assumption
                · grind only
              · grind only
          · grind only
        · grind only
        · grind only
      · rcases h6 with ⟨q6_4_4, q6_4_7, q6_4_14⟩ | ⟨q6_7_4, q6_7_7, q6_7_14⟩ | ⟨q6_14_4, q6_14_7, q6_14_14⟩
        · grind only
        · rcases h7 with ⟨q7_0_0, q7_0_11, q7_0_14⟩ | ⟨q7_11_0, q7_11_11, q7_11_14⟩ | ⟨q7_14_0, q7_14_11, q7_14_14⟩
          · grind only
          · rcases h3 with ⟨q3_9_9, q3_9_10, q3_9_11⟩ | ⟨q3_10_9, q3_10_10, q3_10_11⟩ | ⟨q3_11_9, q3_11_10, q3_11_11⟩
            · grind only
            · grind only
            · rcases h4 with ⟨q4_6_6, q4_6_9, q4_6_12⟩ | ⟨q4_9_6, q4_9_9, q4_9_12⟩ | ⟨q4_12_6, q4_12_9, q4_12_12⟩
              · grind only
              · grind only
              · rcases h5 with ⟨q5_3_3, q5_3_10, q5_3_13⟩ | ⟨q5_10_3, q5_10_10, q5_10_13⟩ | ⟨q5_13_3, q5_13_10, q5_13_13⟩
                · rcases h1 with ⟨q1_3_3, q1_3_4, q1_3_5⟩ | ⟨q1_4_3, q1_4_4, q1_4_5⟩ | ⟨q1_5_3, q1_5_4, q1_5_5⟩
                  · right
                    right
                    left
                    intro t
                    fin_cases t <;> assumption
                  · grind only
                  · grind only
                · grind only
                · grind only
          · grind only
        · grind only
      · grind only
    · grind only
    · grind only
  · rcases h9 with ⟨q9_2_2, q9_2_5, q9_2_12⟩ | ⟨q9_5_2, q9_5_5, q9_5_12⟩ | ⟨q9_12_2, q9_12_5, q9_12_12⟩
    · rcases h1 with ⟨q1_3_3, q1_3_4, q1_3_5⟩ | ⟨q1_4_3, q1_4_4, q1_4_5⟩ | ⟨q1_5_3, q1_5_4, q1_5_5⟩
      · rcases h5 with ⟨q5_3_3, q5_3_10, q5_3_13⟩ | ⟨q5_10_3, q5_10_10, q5_10_13⟩ | ⟨q5_13_3, q5_13_10, q5_13_13⟩
        · rcases h8 with ⟨q8_1_1, q8_1_8, q8_1_13⟩ | ⟨q8_8_1, q8_8_8, q8_8_13⟩ | ⟨q8_13_1, q8_13_8, q8_13_13⟩
          · grind only
          · rcases h2 with ⟨q2_6_6, q2_6_7, q2_6_8⟩ | ⟨q2_7_6, q2_7_7, q2_7_8⟩ | ⟨q2_8_6, q2_8_7, q2_8_8⟩
            · grind only
            · grind only
            · rcases h4 with ⟨q4_6_6, q4_6_9, q4_6_12⟩ | ⟨q4_9_6, q4_9_9, q4_9_12⟩ | ⟨q4_12_6, q4_12_9, q4_12_12⟩
              · grind only
              · rcases h3 with ⟨q3_9_9, q3_9_10, q3_9_11⟩ | ⟨q3_10_9, q3_10_10, q3_10_11⟩ | ⟨q3_11_9, q3_11_10, q3_11_11⟩
                · rcases h6 with ⟨q6_4_4, q6_4_7, q6_4_14⟩ | ⟨q6_7_4, q6_7_7, q6_7_14⟩ | ⟨q6_14_4, q6_14_7, q6_14_14⟩
                  · grind only
                  · grind only
                  · right
                    right
                    right
                    right
                    left
                    intro t
                    fin_cases t <;> assumption
                · grind only
                · grind only
              · grind only
          · grind only
        · grind only
        · grind only
      · rcases h6 with ⟨q6_4_4, q6_4_7, q6_4_14⟩ | ⟨q6_7_4, q6_7_7, q6_7_14⟩ | ⟨q6_14_4, q6_14_7, q6_14_14⟩
        · rcases h7 with ⟨q7_0_0, q7_0_11, q7_0_14⟩ | ⟨q7_11_0, q7_11_11, q7_11_14⟩ | ⟨q7_14_0, q7_14_11, q7_14_14⟩
          · grind only
          · rcases h3 with ⟨q3_9_9, q3_9_10, q3_9_11⟩ | ⟨q3_10_9, q3_10_10, q3_10_11⟩ | ⟨q3_11_9, q3_11_10, q3_11_11⟩
            · grind only
            · grind only
            · rcases h4 with ⟨q4_6_6, q4_6_9, q4_6_12⟩ | ⟨q4_9_6, q4_9_9, q4_9_12⟩ | ⟨q4_12_6, q4_12_9, q4_12_12⟩
              · rcases h2 with ⟨q2_6_6, q2_6_7, q2_6_8⟩ | ⟨q2_7_6, q2_7_7, q2_7_8⟩ | ⟨q2_8_6, q2_8_7, q2_8_8⟩
                · rcases h8 with ⟨q8_1_1, q8_1_8, q8_1_13⟩ | ⟨q8_8_1, q8_8_8, q8_8_13⟩ | ⟨q8_13_1, q8_13_8, q8_13_13⟩
                  · grind only
                  · grind only
                  · right
                    right
                    right
                    right
                    right
                    intro t
                    fin_cases t <;> assumption
                · grind only
                · grind only
              · grind only
              · grind only
          · grind only
        · grind only
        · grind only
      · grind only
    · grind only
    · grind only
end Erdos101.FiveAnchor.Petersen

namespace Erdos101.FiveAnchor.IntegerExample
def points : List (ℤ × ℤ) :=
  [(1680,0),(0,840),(0,0),(240,240),(210,105),(560,560),(0,-840),
    (112,112),(336,672),(0,120),(336,0),(280,140),(420,210),(168,252),(240,0)]

def det (a b c : ℤ × ℤ) : ℤ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def support (i j : ℕ) : List ℕ :=
  let p := points[i]?.getD (0,0)
  let q := points[j]?.getD (0,0)
  (List.range 15).filter fun k => det p q (points[k]?.getD (0,0)) == 0

/-- List all lines by their two earliest point indices. -/
def lineRow (i : ℕ) : List (List ℕ) :=
  ((List.range 15).filterMap fun j =>
    if i < j then
      let s := support i j
      if s.take 2 == [i,j] then some s else none
    else none)

def rows : List (List ℕ) := (List.range 15).flatMap lineRow

def anchorCount (k : ℕ) : ℕ := ((List.range 5).flatMap fun i =>
  ((List.range 5).filter fun j => i < j && (support i j).contains k)).length

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem row0 : lineRow 0 = [[0, 1, 5, 8], [0, 2, 10, 14], [0, 3, 12, 13], [0, 4, 7, 9], [0, 6], [0, 11]] := by decide
private theorem row1 : lineRow 1 = [[1, 2, 6, 9], [1, 3, 10, 11], [1, 4, 13, 14], [1, 7], [1, 12]] := by decide
private theorem row2 : lineRow 2 = [[2, 3, 5, 7], [2, 4, 11, 12], [2, 8], [2, 13]] := by decide
private theorem row3 : lineRow 3 = [[3, 4, 6, 8], [3, 9], [3, 14]] := by decide
private theorem row4 : lineRow 4 = [[4, 5], [4, 10]] := by decide
private theorem row5 : lineRow 5 = [[5, 6, 10, 12], [5, 9, 13], [5, 11], [5, 14]] := by decide
private theorem row6 : lineRow 6 = [[6, 7], [6, 11, 14], [6, 13]] := by decide
private theorem row7 : lineRow 7 = [[7, 8, 13], [7, 10], [7, 11], [7, 12], [7, 14]] := by decide
private theorem row8 : lineRow 8 = [[8, 9], [8, 10], [8, 11], [8, 12], [8, 14]] := by decide
private theorem row9 : lineRow 9 = [[9, 10], [9, 11], [9, 12], [9, 14]] := by decide
private theorem row10 : lineRow 10 = [[10, 13]] := by decide
private theorem row11 : lineRow 11 = [[11, 13]] := by decide
private theorem row12 : lineRow 12 = [[12, 14]] := by decide
private theorem row13 : lineRow 13 = [] := by decide
private theorem row14 : lineRow 14 = [] := by decide
private theorem anchors5 : anchorCount 5 = 2 := by decide
private theorem anchors6 : anchorCount 6 = 2 := by decide
private theorem anchors7 : anchorCount 7 = 2 := by decide
private theorem anchors8 : anchorCount 8 = 2 := by decide
private theorem anchors9 : anchorCount 9 = 2 := by decide
private theorem anchors10 : anchorCount 10 = 2 := by decide
private theorem anchors11 : anchorCount 11 = 2 := by decide
private theorem anchors12 : anchorCount 12 = 2 := by decide
private theorem anchors13 : anchorCount 13 = 2 := by decide
private theorem anchors14 : anchorCount 14 = 2 := by decide
theorem anchor_check : (List.range' 5 10).map anchorCount = List.replicate 10 2 := by
  change [anchorCount 5, anchorCount 6, anchorCount 7, anchorCount 8, anchorCount 9, anchorCount 10, anchorCount 11, anchorCount 12, anchorCount 13, anchorCount 14] = _
  rw [anchors5, anchors6, anchors7, anchors8, anchors9, anchors10, anchors11, anchors12, anchors13, anchors14]
  decide

theorem exact_histogram : points.Nodup ∧
    (rows.all (fun L => L.length ≤ 4)) = true ∧
    (rows.filter (fun L => L.length == 2)).length = 30 ∧
    (rows.filter (fun L => L.length == 3)).length = 3 ∧
    (rows.filter (fun L => L.length == 4)).length = 11 := by
  have h : rows = [[0, 1, 5, 8], [0, 2, 10, 14], [0, 3, 12, 13], [0, 4, 7, 9], [0, 6], [0, 11], [1, 2, 6, 9], [1, 3, 10, 11], [1, 4, 13, 14], [1, 7], [1, 12], [2, 3, 5, 7], [2, 4, 11, 12], [2, 8], [2, 13], [3, 4, 6, 8], [3, 9], [3, 14], [4, 5], [4, 10], [5, 6, 10, 12], [5, 9, 13], [5, 11], [5, 14], [6, 7], [6, 11, 14], [6, 13], [7, 8, 13], [7, 10], [7, 11], [7, 12], [7, 14], [8, 9], [8, 10], [8, 11], [8, 12], [8, 14], [9, 10], [9, 11], [9, 12], [9, 14], [10, 13], [11, 13], [12, 14]] := by
    change lineRow 0 ++ lineRow 1 ++ lineRow 2 ++ lineRow 3 ++ lineRow 4 ++ lineRow 5 ++ lineRow 6 ++ lineRow 7 ++ lineRow 8 ++ lineRow 9 ++ lineRow 10 ++ lineRow 11 ++ lineRow 12 ++ lineRow 13 ++ lineRow 14 ++ [] = _
    rw [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]
    decide
  rw [h]
  decide
end Erdos101.FiveAnchor.IntegerExample
#print axioms Erdos101.FiveAnchor.cramer_det
#print axioms Erdos101.FiveAnchor.preserves_incidence
#print axioms Erdos101.FiveAnchor.four_images
#print axioms Erdos101.FiveAnchor.fifth_image
#print axioms Erdos101.FiveAnchor.intersection_directions
#print axioms Erdos101.FiveAnchor.point_nonzero
#print axioms Erdos101.FiveAnchor.pencil_iff
#print axioms Erdos101.FiveAnchor.at_most_one
#print axioms Erdos101.FiveAnchor.normal_form_of_hit
#print axioms Erdos101.FiveAnchor.swap_conjugates
#print axioms Erdos101.FiveAnchor.Petersen.exact_matchings
#print axioms Erdos101.FiveAnchor.IntegerExample.exact_histogram
#print axioms Erdos101.FiveAnchor.IntegerExample.anchor_check
