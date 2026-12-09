/-
  Standalone Init-only Lean 4.36.0 formalization for:
    "Sub-Probe Marginal Duality and Sharp Upper Bounds for Orthonormal-Basis-Avoiding Sets on S^3"

  Zero external dependencies (pure Lean 4 `Init` only), zero `sorry`, zero `native_decide` / `Lean.ofReduceBool`.
  Compiled with `lean -DwarningAsError=true`.
-/

namespace S3SubprobeDuality

/-! ## 1. Exact Integer Geometry of Peres / F_4 (24 rays, 24 bases, 9 S_8, 16 T_6) -/

abbrev Vec4 := Int × Int × Int × Int

def dot4 (u v : Vec4) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

def norm4 (u : Vec4) : Int := dot4 u u

def f4Rays : Array Vec4 := #[
  (0, 0, 0, 1),
  (0, 0, 1, -1),
  (0, 0, 1, 0),
  (0, 0, 1, 1),
  (0, 1, -1, 0),
  (0, 1, 0, -1),
  (0, 1, 0, 0),
  (0, 1, 0, 1),
  (0, 1, 1, 0),
  (1, -1, -1, -1),
  (1, -1, -1, 1),
  (1, -1, 0, 0),
  (1, -1, 1, -1),
  (1, -1, 1, 1),
  (1, 0, -1, 0),
  (1, 0, 0, -1),
  (1, 0, 0, 0),
  (1, 0, 0, 1),
  (1, 0, 1, 0),
  (1, 1, -1, -1),
  (1, 1, -1, 1),
  (1, 1, 0, 0),
  (1, 1, 1, -1),
  (1, 1, 1, 1)
]

def f4Bases : List (Nat × Nat × Nat × Nat) := [
  (0, 2, 6, 16),
  (0, 2, 11, 21),
  (0, 4, 8, 16),
  (0, 6, 14, 18),
  (1, 3, 6, 16),
  (1, 3, 11, 21),
  (1, 9, 13, 21),
  (1, 11, 19, 23),
  (2, 5, 7, 16),
  (2, 6, 15, 17),
  (3, 10, 12, 21),
  (3, 11, 20, 22),
  (4, 8, 15, 17),
  (4, 9, 17, 22),
  (4, 10, 15, 23),
  (5, 7, 14, 18),
  (5, 9, 18, 20),
  (5, 12, 14, 23),
  (7, 10, 18, 19),
  (7, 13, 14, 22),
  (8, 12, 17, 19),
  (8, 13, 15, 20),
  (9, 13, 20, 22),
  (10, 12, 19, 23)
]

def f4S8 : List ((Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) := [
  ((0, 1, 2, 3), (6, 11, 16, 21)),
  ((0, 5, 6, 7), (2, 14, 16, 18)),
  ((0, 15, 16, 17), (2, 4, 6, 8)),
  ((1, 10, 11, 12), (3, 19, 21, 23)),
  ((1, 20, 21, 22), (3, 9, 11, 13)),
  ((4, 12, 15, 19), (8, 10, 17, 23)),
  ((4, 13, 17, 20), (8, 9, 15, 22)),
  ((5, 10, 14, 19), (7, 12, 18, 23)),
  ((5, 13, 18, 22), (7, 9, 14, 20))
]

def f4T6 : List ((Nat × Nat × Nat) × (Nat × Nat × Nat)) := [
  ((0, 9, 10), (4, 18, 21)),
  ((0, 12, 13), (8, 14, 21)),
  ((0, 19, 20), (8, 11, 18)),
  ((0, 22, 23), (4, 11, 14)),
  ((1, 4, 5), (9, 16, 23)),
  ((1, 7, 8), (13, 16, 19)),
  ((1, 14, 15), (6, 13, 23)),
  ((1, 17, 18), (6, 9, 19)),
  ((2, 9, 12), (5, 17, 21)),
  ((2, 10, 13), (7, 15, 21)),
  ((2, 19, 22), (7, 11, 17)),
  ((2, 20, 23), (5, 11, 15)),
  ((3, 4, 7), (10, 16, 22)),
  ((3, 5, 8), (12, 16, 20)),
  ((3, 14, 17), (6, 12, 22)),
  ((3, 15, 18), (6, 10, 20))
]

def rayAt (i : Nat) : Vec4 := f4Rays.getD i (0, 0, 0, 0)

def isOrth (i j : Nat) : Bool := dot4 (rayAt i) (rayAt j) == 0

def isHalfCosSq (i j : Nat) : Bool :=
  let d := dot4 (rayAt i) (rayAt j)
  2 * d * d == norm4 (rayAt i) * norm4 (rayAt j)

def isQuarterCosSq (i j : Nat) : Bool :=
  let d := dot4 (rayAt i) (rayAt j)
  4 * d * d == norm4 (rayAt i) * norm4 (rayAt j)

def validBasis (b : Nat × Nat × Nat × Nat) : Bool :=
  let (i, j, k, l) := b
  i < j && j < k && k < l && l < 24 &&
  isOrth i j && isOrth i k && isOrth i l && isOrth j k && isOrth j l && isOrth k l

def validR4 (c : Nat × Nat × Nat × Nat) : Bool :=
  let (a0, a1, a2, a3) := c
  isOrth a0 a2 && isOrth a1 a3 &&
  isHalfCosSq a0 a1 && isHalfCosSq a1 a2 && isHalfCosSq a2 a3 && isHalfCosSq a3 a0

def validS8 (s : (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) : Bool :=
  let ((a0, a1, a2, a3), (b0, b1, b2, b3)) := s
  validR4 (a0, a1, a2, a3) && validR4 (b0, b1, b2, b3) &&
  [a0, a1, a2, a3].all (fun u => [b0, b1, b2, b3].all (fun v => isOrth u v))

def validT3 (t : Nat × Nat × Nat) : Bool :=
  let (a0, a1, a2) := t
  isQuarterCosSq a0 a1 && isQuarterCosSq a1 a2 && isQuarterCosSq a2 a0 &&
  dot4 (rayAt a0) (rayAt a1) * dot4 (rayAt a1) (rayAt a2) * dot4 (rayAt a2) (rayAt a0) < 0

def validT6 (t : (Nat × Nat × Nat) × (Nat × Nat × Nat)) : Bool :=
  let ((a0, a1, a2), (b0, b1, b2)) := t
  validT3 (a0, a1, a2) && validT3 (b0, b1, b2) &&
  [a0, a1, a2].all (fun u => [b0, b1, b2].all (fun v => isOrth u v))

theorem f4_geometry_counts :
    f4Rays.size = 24 ∧ f4Bases.length = 24 ∧ f4S8.length = 9 ∧ f4T6.length = 16 := by
  decide

theorem f4_all_bases_orthogonal : f4Bases.all validBasis = true := by decide
theorem f4_all_s8_o4_congruent  : f4S8.all validS8 = true := by decide
theorem f4_all_t6_o4_congruent  : f4T6.all validT6 = true := by decide

/-- Explicit orthogonal O(4) frame conjugating canonical T_6 in F_4 to T_3(60) perp T_3(60) in R_12. -/
theorem canonical_t6_orthogonal_frame :
    let e1 : Vec4 := (1, 1, 0, 0)
    let e2 : Vec4 := (1, -1, 2, 0)
    let e3 : Vec4 := (0, 0, 0, 1)
    let e4 : Vec4 := (1, -1, -1, 0)
    norm4 e1 = 2 ∧ norm4 e2 = 6 ∧ norm4 e3 = 1 ∧ norm4 e4 = 3 ∧
    dot4 e1 e2 = 0 ∧ dot4 e1 e3 = 0 ∧ dot4 e1 e4 = 0 ∧
    dot4 e2 e3 = 0 ∧ dot4 e2 e4 = 0 ∧ dot4 e3 e4 = 0 := by
  decide

/-! ## 2. Exact 11-Term Certificate Weights & Pure-Kernel R_12 Exhaustive Verification (2,985,984 Pairs) -/

def c4Type (m4 : Nat) : Nat :=
  match m4 % 16 with
  | 0 => 0
  | 1 | 2 | 4 | 8 => 1
  | 3 | 6 | 9 | 12 => 2
  | 5 | 10 => 3
  | 7 | 11 | 13 | 14 => 4
  | _ => 5

def s8W (u v : Nat) : Int :=
  match u, v with
  | 0, 2 | 2, 0 => 6
  | 0, 5 | 5, 0 => -2
  | 1, 2 | 2, 1 => 4
  | 1, 4 | 4, 1 => -2
  | 1, 5 | 5, 1 => -2
  | 2, 2 => 2
  | 2, 3 | 3, 2 => 2
  | 2, 5 | 5, 2 => -2
  | _, _ => 0

def t6W (p q : Nat) : Int :=
  match p, q with
  | 0, 2 | 2, 0 => 4
  | 1, 2 | 2, 1 => 2
  | 2, 2 => -5
  | _, _ => 0

def pow2Fast : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32
  | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048
  | n => 2 ^ n

def bitAt (m i : Nat) : Nat := (m / pow2Fast i) % 2

structure C12Profile where
  c4_0 : Nat
  c4_1 : Nat
  c4_2 : Nat
  c4_3 : Nat
  c4_4 : Nat
  c4_5 : Nat
  c3_0 : Nat
  c3_1 : Nat
  c3_2 : Nat
  c3_3 : Nat
  deriving DecidableEq, BEq

def c4Of (p : C12Profile) (i : Nat) : Int :=
  match i with
  | 0 => p.c4_0
  | 1 => p.c4_1
  | 2 => p.c4_2
  | 3 => p.c4_3
  | 4 => p.c4_4
  | _ => p.c4_5

def c3Of (p : C12Profile) (i : Nat) : Int :=
  match i with
  | 0 => p.c3_0
  | 1 => p.c3_1
  | 2 => p.c3_2
  | _ => p.c3_3

def circle12Profile (m : Nat) : C12Profile :=
  let r4 (i : Nat) := c4Type (bitAt m i + 2 * bitAt m (i+3) + 4 * bitAt m (i+6) + 8 * bitAt m (i+9))
  let t0 := r4 0; let t1 := r4 1; let t2 := r4 2
  let cnt4 (k : Nat) := (if t0 == k then 1 else 0) + (if t1 == k then 1 else 0) + (if t2 == k then 1 else 0)
  let t3 (i : Nat) := bitAt m i + bitAt m (i+4) + bitAt m (i+8)
  let p0 := t3 0; let p1 := t3 1; let p2 := t3 2; let p3 := t3 3
  let cnt3 (k : Nat) := (if p0 == k then 1 else 0) + (if p1 == k then 1 else 0) +
                        (if p2 == k then 1 else 0) + (if p3 == k then 1 else 0)
  ⟨cnt4 0, cnt4 1, cnt4 2, cnt4 3, cnt4 4, cnt4 5, cnt3 0, cnt3 1, cnt3 2, cnt3 3⟩

def profileR12Score (a b : C12Profile) : Int :=
  let s8 : Int :=
    6 * (a.c4_0 * b.c4_2 + a.c4_2 * b.c4_0) +
    (-2) * (a.c4_0 * b.c4_5 + a.c4_5 * b.c4_0) +
    4 * (a.c4_1 * b.c4_2 + a.c4_2 * b.c4_1) +
    (-2) * (a.c4_1 * b.c4_4 + a.c4_4 * b.c4_1) +
    (-2) * (a.c4_1 * b.c4_5 + a.c4_5 * b.c4_1) +
    2 * (a.c4_2 * b.c4_2) +
    2 * (a.c4_2 * b.c4_3 + a.c4_3 * b.c4_2) +
    (-2) * (a.c4_2 * b.c4_5 + a.c4_5 * b.c4_2)
  let t6 : Int :=
    4 * (a.c3_0 * b.c3_2 + a.c3_2 * b.c3_0) +
    2 * (a.c3_1 * b.c3_2 + a.c3_2 * b.c3_1) +
    (-5) * (a.c3_2 * b.c3_2)
  0 - (s8 + t6)

def rawR12Score (m1 m2 : Nat) : Int :=
  let r4 (m i : Nat) := c4Type (bitAt m i + 2 * bitAt m (i+3) + 4 * bitAt m (i+6) + 8 * bitAt m (i+9))
  let t3 (m i : Nat) := bitAt m i + bitAt m (i+4) + bitAt m (i+8)
  let s8 :=
    s8W (r4 m1 0) (r4 m2 0) + s8W (r4 m1 0) (r4 m2 1) + s8W (r4 m1 0) (r4 m2 2) +
    s8W (r4 m1 1) (r4 m2 0) + s8W (r4 m1 1) (r4 m2 1) + s8W (r4 m1 1) (r4 m2 2) +
    s8W (r4 m1 2) (r4 m2 0) + s8W (r4 m1 2) (r4 m2 1) + s8W (r4 m1 2) (r4 m2 2)
  let t6 :=
    t6W (t3 m1 0) (t3 m2 0) + t6W (t3 m1 0) (t3 m2 1) + t6W (t3 m1 0) (t3 m2 2) + t6W (t3 m1 0) (t3 m2 3) +
    t6W (t3 m1 1) (t3 m2 0) + t6W (t3 m1 1) (t3 m2 1) + t6W (t3 m1 1) (t3 m2 2) + t6W (t3 m1 1) (t3 m2 3) +
    t6W (t3 m1 2) (t3 m2 0) + t6W (t3 m1 2) (t3 m2 1) + t6W (t3 m1 2) (t3 m2 2) + t6W (t3 m1 2) (t3 m2 3) +
    t6W (t3 m1 3) (t3 m2 0) + t6W (t3 m1 3) (t3 m2 1) + t6W (t3 m1 3) (t3 m2 2) + t6W (t3 m1 3) (t3 m2 3)
  0 - (s8 + t6)

def isBasisFree6 (m : Nat) : Bool :=
  (bitAt m 0 * bitAt m 6 == 0) && (bitAt m 1 * bitAt m 7 == 0) &&
  (bitAt m 2 * bitAt m 8 == 0) && (bitAt m 3 * bitAt m 9 == 0) &&
  (bitAt m 4 * bitAt m 10 == 0) && (bitAt m 5 * bitAt m 11 == 0)

inductive ProfTree where
  | empty : ProfTree
  | node : Nat → C12Profile → ProfTree → ProfTree → ProfTree

def packKey (p : C12Profile) : Nat :=
  ((((((((p.c4_0 * 5 + p.c4_1) * 5 + p.c4_2) * 5 + p.c4_3) * 5 + p.c4_4) * 5 + p.c4_5) * 5 + p.c3_0) * 5 + p.c3_1) * 5 + p.c3_2) * 5 + p.c3_3

def profTreeMem (p : C12Profile) (k : Nat) : ProfTree → Bool
  | ProfTree.empty => false
  | ProfTree.node nk np l r =>
    if k < nk then profTreeMem p k l
    else if nk < k then profTreeMem p k r
    else p.c4_0 == np.c4_0 && p.c4_1 == np.c4_1 && p.c4_2 == np.c4_2 && p.c4_3 == np.c4_3 && p.c4_4 == np.c4_4 && p.c4_5 == np.c4_5 && p.c3_0 == np.c3_0 && p.c3_1 == np.c3_1 && p.c3_2 == np.c3_2 && p.c3_3 == np.c3_3

def profTreeAll (f : C12Profile → Bool) : ProfTree → Bool
  | ProfTree.empty => true
  | ProfTree.node _ np l r => f np && profTreeAll f l && profTreeAll f r

theorem profTreeMem_all (f : C12Profile → Bool) (p : C12Profile) (k : Nat) :
    ∀ t : ProfTree, profTreeAll f t = true → profTreeMem p k t = true → f p = true := by
  intro t
  induction t with
  | empty => intro _ hm; simp [profTreeMem] at hm
  | node nk np l r ihl ihr =>
    intro hall hm
    unfold profTreeAll at hall; simp only [Bool.and_eq_true] at hall
    unfold profTreeMem at hm
    split at hm
    · exact ihl hall.1.2 hm
    · split at hm
      · exact ihr hall.2 hm
      · cases p; cases np
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        exact hall.1.1

def treeA24 : ProfTree := ProfTree.node 1172155 ⟨0, 3, 0, 0, 0, 0, 2, 1, 1, 0⟩ (ProfTree.node 547131 ⟨0, 1, 2, 0, 0, 0, 2, 0, 1, 1⟩ (ProfTree.node 546955 ⟨0, 1, 2, 0, 0, 0, 0, 3, 1, 0⟩ (ProfTree.node 234531 ⟨0, 0, 3, 0, 0, 0, 1, 1, 1, 1⟩ (ProfTree.node 234435 ⟨0, 0, 3, 0, 0, 0, 0, 2, 2, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 234627 ⟨0, 0, 3, 0, 0, 0, 2, 0, 0, 2⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 547051 ⟨0, 1, 2, 0, 0, 0, 1, 2, 0, 1⟩ (ProfTree.node 547035 ⟨0, 1, 2, 0, 0, 0, 1, 1, 2, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.empty))) (ProfTree.node 859635 ⟨0, 2, 1, 0, 0, 0, 2, 0, 2, 0⟩ (ProfTree.node 859555 ⟨0, 2, 1, 0, 0, 0, 1, 2, 1, 0⟩ (ProfTree.node 859475 ⟨0, 2, 1, 0, 0, 0, 0, 4, 0, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.empty)) (ProfTree.node 1172075 ⟨0, 3, 0, 0, 0, 0, 1, 3, 0, 0⟩ (ProfTree.node 859651 ⟨0, 2, 1, 0, 0, 0, 2, 1, 0, 1⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.empty)))) (ProfTree.node 2422155 ⟨1, 1, 1, 0, 0, 0, 2, 1, 1, 0⟩ (ProfTree.node 2109555 ⟨1, 0, 2, 0, 0, 0, 1, 2, 1, 0⟩ (ProfTree.node 2109475 ⟨1, 0, 2, 0, 0, 0, 0, 4, 0, 0⟩ (ProfTree.node 1172251 ⟨0, 3, 0, 0, 0, 0, 3, 0, 0, 1⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.empty)) (ProfTree.node 2422075 ⟨1, 1, 1, 0, 0, 0, 1, 3, 0, 0⟩ (ProfTree.node 2109635 ⟨1, 0, 2, 0, 0, 0, 2, 0, 2, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.empty))) (ProfTree.node 3984675 ⟨2, 0, 1, 0, 0, 0, 2, 2, 0, 0⟩ (ProfTree.node 2734755 ⟨1, 2, 0, 0, 0, 0, 3, 0, 1, 0⟩ (ProfTree.node 2734675 ⟨1, 2, 0, 0, 0, 0, 2, 2, 0, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.empty)) (ProfTree.node 5859875 ⟨3, 0, 0, 0, 0, 0, 4, 0, 0, 0⟩ (ProfTree.node 4297275 ⟨2, 1, 0, 0, 0, 0, 3, 1, 0, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.empty))))

def treeP123 : ProfTree := ProfTree.node 422035 ⟨0, 1, 0, 2, 0, 0, 1, 1, 2, 0⟩ (ProfTree.node 96931 ⟨0, 0, 1, 1, 1, 0, 0, 2, 1, 1⟩ (ProfTree.node 31927 ⟨0, 0, 0, 2, 0, 1, 0, 2, 0, 2⟩ (ProfTree.node 16887 ⟨0, 0, 0, 1, 0, 2, 0, 0, 2, 2⟩ (ProfTree.node 6903 ⟨0, 0, 0, 0, 2, 1, 0, 1, 0, 3⟩ (ProfTree.node 4383 ⟨0, 0, 0, 0, 1, 2, 0, 0, 1, 3⟩ (ProfTree.node 1879 ⟨0, 0, 0, 0, 0, 3, 0, 0, 0, 4⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 6887 ⟨0, 0, 0, 0, 2, 1, 0, 0, 2, 2⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 9407 ⟨0, 0, 0, 0, 3, 0, 0, 1, 1, 2⟩ (ProfTree.node 9391 ⟨0, 0, 0, 0, 3, 0, 0, 0, 3, 1⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 9503 ⟨0, 0, 0, 0, 3, 0, 1, 0, 0, 3⟩ (ProfTree.empty) (ProfTree.empty)))) (ProfTree.node 21911 ⟨0, 0, 0, 1, 2, 0, 0, 1, 2, 1⟩ (ProfTree.node 19407 ⟨0, 0, 0, 1, 1, 1, 0, 1, 1, 2⟩ (ProfTree.node 19391 ⟨0, 0, 0, 1, 1, 1, 0, 0, 3, 1⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 21895 ⟨0, 0, 0, 1, 2, 0, 0, 0, 4, 0⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 22007 ⟨0, 0, 0, 1, 2, 0, 1, 0, 1, 2⟩ (ProfTree.node 21927 ⟨0, 0, 0, 1, 2, 0, 0, 2, 0, 2⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 31895 ⟨0, 0, 0, 2, 0, 1, 0, 0, 4, 0⟩ (ProfTree.empty) (ProfTree.empty))))) (ProfTree.node 81907 ⟨0, 0, 1, 0, 1, 1, 0, 1, 1, 2⟩ (ProfTree.node 46935 ⟨0, 0, 0, 3, 0, 0, 0, 2, 2, 0⟩ (ProfTree.node 34431 ⟨0, 0, 0, 2, 1, 0, 0, 2, 1, 1⟩ (ProfTree.node 34415 ⟨0, 0, 0, 2, 1, 0, 0, 1, 3, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 34527 ⟨0, 0, 0, 2, 1, 0, 1, 1, 0, 2⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 79387 ⟨0, 0, 1, 0, 0, 2, 0, 0, 2, 2⟩ (ProfTree.node 47127 ⟨0, 0, 0, 3, 0, 0, 2, 0, 0, 2⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 81891 ⟨0, 0, 1, 0, 1, 1, 0, 0, 3, 1⟩ (ProfTree.empty) (ProfTree.empty)))) (ProfTree.node 84507 ⟨0, 0, 1, 0, 2, 0, 1, 0, 1, 2⟩ (ProfTree.node 84411 ⟨0, 0, 1, 0, 2, 0, 0, 1, 2, 1⟩ (ProfTree.node 84395 ⟨0, 0, 1, 0, 2, 0, 0, 0, 4, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 84427 ⟨0, 0, 1, 0, 2, 0, 0, 2, 0, 2⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 96915 ⟨0, 0, 1, 1, 1, 0, 0, 1, 3, 0⟩ (ProfTree.node 94411 ⟨0, 0, 1, 1, 0, 1, 0, 1, 2, 1⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.empty))))) (ProfTree.node 234531 ⟨0, 0, 3, 0, 0, 0, 1, 1, 1, 1⟩ (ProfTree.node 159431 ⟨0, 0, 2, 0, 1, 0, 0, 2, 1, 1⟩ (ProfTree.node 156895 ⟨0, 0, 2, 0, 0, 1, 0, 0, 4, 0⟩ (ProfTree.node 109435 ⟨0, 0, 1, 2, 0, 0, 0, 2, 2, 0⟩ (ProfTree.node 97011 ⟨0, 0, 1, 1, 1, 0, 1, 0, 2, 1⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 109531 ⟨0, 0, 1, 2, 0, 0, 1, 1, 1, 1⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 156927 ⟨0, 0, 2, 0, 0, 1, 0, 2, 0, 2⟩ (ProfTree.node 156911 ⟨0, 0, 2, 0, 0, 1, 0, 1, 2, 1⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 159415 ⟨0, 0, 2, 0, 1, 0, 0, 1, 3, 0⟩ (ProfTree.empty) (ProfTree.empty)))) (ProfTree.node 171951 ⟨0, 0, 2, 1, 0, 0, 0, 3, 0, 1⟩ (ProfTree.node 159527 ⟨0, 0, 2, 0, 1, 0, 1, 1, 0, 2⟩ (ProfTree.node 159511 ⟨0, 0, 2, 0, 1, 0, 1, 0, 2, 1⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 171935 ⟨0, 0, 2, 1, 0, 0, 0, 2, 2, 0⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 172031 ⟨0, 0, 2, 1, 0, 0, 1, 1, 1, 1⟩ (ProfTree.node 172015 ⟨0, 0, 2, 1, 0, 0, 1, 0, 3, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 234435 ⟨0, 0, 3, 0, 0, 0, 0, 2, 2, 0⟩ (ProfTree.empty) (ProfTree.empty))))) (ProfTree.node 406915 ⟨0, 1, 0, 1, 0, 1, 0, 1, 3, 0⟩ (ProfTree.node 394411 ⟨0, 1, 0, 0, 1, 1, 0, 1, 2, 1⟩ (ProfTree.node 391891 ⟨0, 1, 0, 0, 0, 2, 0, 0, 3, 1⟩ (ProfTree.node 234627 ⟨0, 0, 3, 0, 0, 0, 2, 0, 0, 2⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 394395 ⟨0, 1, 0, 0, 1, 1, 0, 0, 4, 0⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 396931 ⟨0, 1, 0, 0, 2, 0, 0, 2, 1, 1⟩ (ProfTree.node 396915 ⟨0, 1, 0, 0, 2, 0, 0, 1, 3, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 397011 ⟨0, 1, 0, 0, 2, 0, 1, 0, 2, 1⟩ (ProfTree.empty) (ProfTree.empty)))) (ProfTree.node 409515 ⟨0, 1, 0, 1, 1, 0, 1, 0, 3, 0⟩ (ProfTree.node 409435 ⟨0, 1, 0, 1, 1, 0, 0, 2, 2, 0⟩ (ProfTree.node 406931 ⟨0, 1, 0, 1, 0, 1, 0, 2, 1, 1⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 409451 ⟨0, 1, 0, 1, 1, 0, 0, 3, 0, 1⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 421955 ⟨0, 1, 0, 2, 0, 0, 0, 3, 1, 0⟩ (ProfTree.node 409531 ⟨0, 1, 0, 1, 1, 0, 1, 1, 1, 1⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.empty)))))) (ProfTree.node 1954395 ⟨1, 0, 0, 0, 0, 2, 0, 0, 4, 0⟩ (ProfTree.node 781951 ⟨0, 2, 0, 0, 0, 1, 0, 3, 0, 1⟩ (ProfTree.node 484455 ⟨0, 1, 1, 1, 0, 0, 0, 3, 1, 0⟩ (ProfTree.node 471935 ⟨0, 1, 1, 0, 1, 0, 0, 2, 2, 0⟩ (ProfTree.node 469415 ⟨0, 1, 1, 0, 0, 1, 0, 1, 3, 0⟩ (ProfTree.node 422131 ⟨0, 1, 0, 2, 0, 0, 2, 0, 1, 1⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 469431 ⟨0, 1, 1, 0, 0, 1, 0, 2, 1, 1⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 472015 ⟨0, 1, 1, 0, 1, 0, 1, 0, 3, 0⟩ (ProfTree.node 471951 ⟨0, 1, 1, 0, 1, 0, 0, 3, 0, 1⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 472031 ⟨0, 1, 1, 0, 1, 0, 1, 1, 1, 1⟩ (ProfTree.empty) (ProfTree.empty)))) (ProfTree.node 547035 ⟨0, 1, 2, 0, 0, 0, 1, 1, 2, 0⟩ (ProfTree.node 484551 ⟨0, 1, 1, 1, 0, 0, 1, 2, 0, 1⟩ (ProfTree.node 484535 ⟨0, 1, 1, 1, 0, 0, 1, 1, 2, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 546955 ⟨0, 1, 2, 0, 0, 0, 0, 3, 1, 0⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 547131 ⟨0, 1, 2, 0, 0, 0, 2, 0, 1, 1⟩ (ProfTree.node 547051 ⟨0, 1, 2, 0, 0, 0, 1, 2, 0, 1⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 781935 ⟨0, 2, 0, 0, 0, 1, 0, 2, 2, 0⟩ (ProfTree.empty) (ProfTree.empty))))) (ProfTree.node 859475 ⟨0, 2, 1, 0, 0, 0, 0, 4, 0, 0⟩ (ProfTree.node 796975 ⟨0, 2, 0, 1, 0, 0, 0, 4, 0, 0⟩ (ProfTree.node 784535 ⟨0, 2, 0, 0, 1, 0, 1, 1, 2, 0⟩ (ProfTree.node 784455 ⟨0, 2, 0, 0, 1, 0, 0, 3, 1, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 784551 ⟨0, 2, 0, 0, 1, 0, 1, 2, 0, 1⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 797135 ⟨0, 2, 0, 1, 0, 0, 2, 0, 2, 0⟩ (ProfTree.node 797055 ⟨0, 2, 0, 1, 0, 0, 1, 2, 1, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 797151 ⟨0, 2, 0, 1, 0, 0, 2, 1, 0, 1⟩ (ProfTree.empty) (ProfTree.empty)))) (ProfTree.node 1172075 ⟨0, 3, 0, 0, 0, 0, 1, 3, 0, 0⟩ (ProfTree.node 859635 ⟨0, 2, 1, 0, 0, 0, 2, 0, 2, 0⟩ (ProfTree.node 859555 ⟨0, 2, 1, 0, 0, 0, 1, 2, 1, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 859651 ⟨0, 2, 1, 0, 0, 0, 2, 1, 0, 1⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 1172251 ⟨0, 3, 0, 0, 0, 0, 3, 0, 0, 1⟩ (ProfTree.node 1172155 ⟨0, 3, 0, 0, 0, 0, 2, 1, 1, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.empty))))) (ProfTree.node 2344455 ⟨1, 1, 0, 0, 0, 1, 0, 3, 1, 0⟩ (ProfTree.node 1984635 ⟨1, 0, 0, 2, 0, 0, 2, 0, 2, 0⟩ (ProfTree.node 1969435 ⟨1, 0, 0, 1, 0, 1, 0, 2, 2, 0⟩ (ProfTree.node 1959435 ⟨1, 0, 0, 0, 2, 0, 0, 2, 2, 0⟩ (ProfTree.node 1956915 ⟨1, 0, 0, 0, 1, 1, 0, 1, 3, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 1959515 ⟨1, 0, 0, 0, 2, 0, 1, 0, 3, 0⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 1972035 ⟨1, 0, 0, 1, 1, 0, 1, 1, 2, 0⟩ (ProfTree.node 1971955 ⟨1, 0, 0, 1, 1, 0, 0, 3, 1, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 1984475 ⟨1, 0, 0, 2, 0, 0, 0, 4, 0, 0⟩ (ProfTree.empty) (ProfTree.empty)))) (ProfTree.node 2047055 ⟨1, 0, 1, 1, 0, 0, 1, 2, 1, 0⟩ (ProfTree.node 2034455 ⟨1, 0, 1, 0, 1, 0, 0, 3, 1, 0⟩ (ProfTree.node 2031935 ⟨1, 0, 1, 0, 0, 1, 0, 2, 2, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 2034535 ⟨1, 0, 1, 0, 1, 0, 1, 1, 2, 0⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 2109555 ⟨1, 0, 2, 0, 0, 0, 1, 2, 1, 0⟩ (ProfTree.node 2109475 ⟨1, 0, 2, 0, 0, 0, 0, 4, 0, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 2109635 ⟨1, 0, 2, 0, 0, 0, 2, 0, 2, 0⟩ (ProfTree.empty) (ProfTree.empty))))) (ProfTree.node 2734755 ⟨1, 2, 0, 0, 0, 0, 3, 0, 1, 0⟩ (ProfTree.node 2359655 ⟨1, 1, 0, 1, 0, 0, 2, 1, 1, 0⟩ (ProfTree.node 2347055 ⟨1, 1, 0, 0, 1, 0, 1, 2, 1, 0⟩ (ProfTree.node 2346975 ⟨1, 1, 0, 0, 1, 0, 0, 4, 0, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 2359575 ⟨1, 1, 0, 1, 0, 0, 1, 3, 0, 0⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 2422155 ⟨1, 1, 1, 0, 0, 0, 2, 1, 1, 0⟩ (ProfTree.node 2422075 ⟨1, 1, 1, 0, 0, 0, 1, 3, 0, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 2734675 ⟨1, 2, 0, 0, 0, 0, 2, 2, 0, 0⟩ (ProfTree.empty) (ProfTree.empty)))) (ProfTree.node 3984675 ⟨2, 0, 1, 0, 0, 0, 2, 2, 0, 0⟩ (ProfTree.node 3909575 ⟨2, 0, 0, 0, 1, 0, 1, 3, 0, 0⟩ (ProfTree.node 3906975 ⟨2, 0, 0, 0, 0, 1, 0, 4, 0, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.node 3922175 ⟨2, 0, 0, 1, 0, 0, 2, 2, 0, 0⟩ (ProfTree.empty) (ProfTree.empty))) (ProfTree.node 5859875 ⟨3, 0, 0, 0, 0, 0, 4, 0, 0, 0⟩ (ProfTree.node 4297275 ⟨2, 1, 0, 0, 0, 0, 3, 1, 0, 0⟩ (ProfTree.empty) (ProfTree.empty)) (ProfTree.empty))))))

/-- Binary divide-and-conquer checker (depth 12 for 2^12 = 4096, zero stack blowup!). -/
def checkPow2 (f : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => f lo
  | d + 1, lo => checkPow2 f d lo && checkPow2 f d (lo + (1 <<< d))

theorem checkPow2_sound (f : Nat → Bool) :
    ∀ d lo m, checkPow2 f d lo = true → lo ≤ m → m < lo + (1 <<< d) → f m = true := by
  intro d
  induction d with
  | zero =>
    intro lo m hchk hlo hhi
    have hpow : (1 <<< 0) = 1 := rfl
    have heq : m = lo := by omega
    subst heq; exact hchk
  | succ k ih =>
    intro lo m hchk hlo hhi
    unfold checkPow2 at hchk
    simp only [Bool.and_eq_true] at hchk
    have hshift : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by
      simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
    by_cases hmid : m < lo + (1 <<< k)
    · exact ih lo m hchk.1 hlo hmid
    · exact ih (lo + (1 <<< k)) m hchk.2 (by omega) (by omega)

def checkA6Mask (m : Nat) : Bool :=
  if isBasisFree6 m then
    let p := circle12Profile m
    profTreeMem p (packKey p) treeA24
  else true

def checkP12Mask (m : Nat) : Bool :=
  let p := circle12Profile m
  profTreeMem p (packKey p) treeP123

set_option maxHeartbeats 2000000 in
theorem profA24_all_covered : checkPow2 checkA6Mask 12 0 = true := by decide

set_option maxHeartbeats 2000000 in
theorem profP123_all_covered : checkPow2 checkP12Mask 12 0 = true := by decide

set_option maxHeartbeats 2000000 in
theorem prof_pairs_all_le_18 :
    profTreeAll (fun a => profTreeAll (fun b => decide (profileR12Score a b ≤ 18)) treeP123) treeA24 = true := by
  decide

/-- Pure-kernel algebraic identity: single S_8 term sum equals profile bilinear form! -/
private theorem s8_sum_eq_bilinear (t0 t1 t2 u0 u1 u2 : Nat)
    (ht0 : t0 < 6) (ht1 : t1 < 6) (ht2 : t2 < 6)
    (hu0 : u0 < 6) (hu1 : u1 < 6) (hu2 : u2 < 6) :
    s8W t0 u0 + s8W t0 u1 + s8W t0 u2 +
    s8W t1 u0 + s8W t1 u1 + s8W t1 u2 +
    s8W t2 u0 + s8W t2 u1 + s8W t2 u2 =
    let ca (k : Nat) : Int := (if t0 == k then 1 else 0) + (if t1 == k then 1 else 0) + (if t2 == k then 1 else 0)
    let cb (k : Nat) : Int := (if u0 == k then 1 else 0) + (if u1 == k then 1 else 0) + (if u2 == k then 1 else 0)
    6 * (ca 0 * cb 2 + ca 2 * cb 0) + (-2) * (ca 0 * cb 5 + ca 5 * cb 0) +
    4 * (ca 1 * cb 2 + ca 2 * cb 1) + (-2) * (ca 1 * cb 4 + ca 4 * cb 1) +
    (-2) * (ca 1 * cb 5 + ca 5 * cb 1) + 2 * (ca 2 * cb 2) +
    2 * (ca 2 * cb 3 + ca 3 * cb 2) + (-2) * (ca 2 * cb 5 + ca 5 * cb 2) := by
  have hpair : ∀ x y : Nat, x < 6 → y < 6 →
      s8W x y =
      6 * ((if x == 0 then (1:Int) else 0) * (if y == 2 then 1 else 0) + (if x == 2 then 1 else 0) * (if y == 0 then 1 else 0)) +
      (-2) * ((if x == 0 then (1:Int) else 0) * (if y == 5 then 1 else 0) + (if x == 5 then 1 else 0) * (if y == 0 then 1 else 0)) +
      4 * ((if x == 1 then (1:Int) else 0) * (if y == 2 then 1 else 0) + (if x == 2 then 1 else 0) * (if y == 1 then 1 else 0)) +
      (-2) * ((if x == 1 then (1:Int) else 0) * (if y == 4 then 1 else 0) + (if x == 4 then 1 else 0) * (if y == 1 then 1 else 0)) +
      (-2) * ((if x == 1 then (1:Int) else 0) * (if y == 5 then 1 else 0) + (if x == 5 then 1 else 0) * (if y == 1 then 1 else 0)) +
      2 * ((if x == 2 then (1:Int) else 0) * (if y == 2 then 1 else 0)) +
      2 * ((if x == 2 then (1:Int) else 0) * (if y == 3 then 1 else 0) + (if x == 3 then 1 else 0) * (if y == 2 then 1 else 0)) +
      (-2) * ((if x == 2 then (1:Int) else 0) * (if y == 5 then 1 else 0) + (if x == 5 then 1 else 0) * (if y == 2 then 1 else 0)) := by
    intro x y hx hy
    match x, y with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => rfl
    | _ + 6, _ => omega
    | _, _ + 6 => omega
  rw [hpair t0 u0 ht0 hu0, hpair t0 u1 ht0 hu1, hpair t0 u2 ht0 hu2,
      hpair t1 u0 ht1 hu0, hpair t1 u1 ht1 hu1, hpair t1 u2 ht1 hu2,
      hpair t2 u0 ht2 hu0, hpair t2 u1 ht2 hu1, hpair t2 u2 ht2 hu2]
  dsimp only
  grind

private theorem t6_sum_eq_bilinear (p0 p1 p2 p3 q0 q1 q2 q3 : Nat)
    (hp0 : p0 < 4) (hp1 : p1 < 4) (hp2 : p2 < 4) (hp3 : p3 < 4)
    (hq0 : q0 < 4) (hq1 : q1 < 4) (hq2 : q2 < 4) (hq3 : q3 < 4) :
    t6W p0 q0 + t6W p0 q1 + t6W p0 q2 + t6W p0 q3 +
    t6W p1 q0 + t6W p1 q1 + t6W p1 q2 + t6W p1 q3 +
    t6W p2 q0 + t6W p2 q1 + t6W p2 q2 + t6W p2 q3 +
    t6W p3 q0 + t6W p3 q1 + t6W p3 q2 + t6W p3 q3 =
    let ca (k : Nat) : Int := (if p0 == k then 1 else 0) + (if p1 == k then 1 else 0) +
                              (if p2 == k then 1 else 0) + (if p3 == k then 1 else 0)
    let cb (k : Nat) : Int := (if q0 == k then 1 else 0) + (if q1 == k then 1 else 0) +
                              (if q2 == k then 1 else 0) + (if q3 == k then 1 else 0)
    4 * (ca 0 * cb 2 + ca 2 * cb 0) + 2 * (ca 1 * cb 2 + ca 2 * cb 1) + (-5) * (ca 2 * cb 2) := by
  have hpair : ∀ x y : Nat, x < 4 → y < 4 →
      t6W x y =
      4 * ((if x == 0 then (1:Int) else 0) * (if y == 2 then 1 else 0) + (if x == 2 then 1 else 0) * (if y == 0 then 1 else 0)) +
      2 * ((if x == 1 then (1:Int) else 0) * (if y == 2 then 1 else 0) + (if x == 2 then 1 else 0) * (if y == 1 then 1 else 0)) +
      (-5) * ((if x == 2 then (1:Int) else 0) * (if y == 2 then 1 else 0)) := by
    intro x y hx hy
    match x, y with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3
    | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
    | _ + 4, _ => omega
    | _, _ + 4 => omega
  rw [hpair p0 q0 hp0 hq0, hpair p0 q1 hp0 hq1, hpair p0 q2 hp0 hq2, hpair p0 q3 hp0 hq3,
      hpair p1 q0 hp1 hq0, hpair p1 q1 hp1 hq1, hpair p1 q2 hp1 hq2, hpair p1 q3 hp1 hq3,
      hpair p2 q0 hp2 hq0, hpair p2 q1 hp2 hq1, hpair p2 q2 hp2 hq2, hpair p2 q3 hp2 hq3,
      hpair p3 q0 hp3 hq0, hpair p3 q1 hp3 hq1, hpair p3 q2 hp3 hq2, hpair p3 q3 hp3 hq3]
  dsimp only
  grind

private theorem c4Type_lt_6 (n : Nat) : c4Type n < 6 := by
  unfold c4Type
  have h : n % 16 < 16 := Nat.mod_lt n (by decide)
  generalize n % 16 = r at h ⊢
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => omega

private theorem bitAt_le_1 (m i : Nat) : bitAt m i ≤ 1 := by
  unfold bitAt
  have : (m / pow2Fast i) % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

theorem rawR12Score_eq_profile (m1 m2 : Nat) :
    rawR12Score m1 m2 = profileR12Score (circle12Profile m1) (circle12Profile m2) := by
  unfold rawR12Score profileR12Score circle12Profile
  dsimp only
  have hs := s8_sum_eq_bilinear
    (c4Type (bitAt m1 0 + 2 * bitAt m1 (0 + 3) + 4 * bitAt m1 (0 + 6) + 8 * bitAt m1 (0 + 9)))
    (c4Type (bitAt m1 1 + 2 * bitAt m1 (1 + 3) + 4 * bitAt m1 (1 + 6) + 8 * bitAt m1 (1 + 9)))
    (c4Type (bitAt m1 2 + 2 * bitAt m1 (2 + 3) + 4 * bitAt m1 (2 + 6) + 8 * bitAt m1 (2 + 9)))
    (c4Type (bitAt m2 0 + 2 * bitAt m2 (0 + 3) + 4 * bitAt m2 (0 + 6) + 8 * bitAt m2 (0 + 9)))
    (c4Type (bitAt m2 1 + 2 * bitAt m2 (1 + 3) + 4 * bitAt m2 (1 + 6) + 8 * bitAt m2 (1 + 9)))
    (c4Type (bitAt m2 2 + 2 * bitAt m2 (2 + 3) + 4 * bitAt m2 (2 + 6) + 8 * bitAt m2 (2 + 9)))
    (c4Type_lt_6 _) (c4Type_lt_6 _) (c4Type_lt_6 _) (c4Type_lt_6 _) (c4Type_lt_6 _) (c4Type_lt_6 _)
  have ht := t6_sum_eq_bilinear
    (bitAt m1 0 + bitAt m1 (0 + 4) + bitAt m1 (0 + 8))
    (bitAt m1 1 + bitAt m1 (1 + 4) + bitAt m1 (1 + 8))
    (bitAt m1 2 + bitAt m1 (2 + 4) + bitAt m1 (2 + 8))
    (bitAt m1 3 + bitAt m1 (3 + 4) + bitAt m1 (3 + 8))
    (bitAt m2 0 + bitAt m2 (0 + 4) + bitAt m2 (0 + 8))
    (bitAt m2 1 + bitAt m2 (1 + 4) + bitAt m2 (1 + 8))
    (bitAt m2 2 + bitAt m2 (2 + 4) + bitAt m2 (2 + 8))
    (bitAt m2 3 + bitAt m2 (3 + 4) + bitAt m2 (3 + 8))
    (by have := bitAt_le_1 m1 0; have := bitAt_le_1 m1 (0 + 4); have := bitAt_le_1 m1 (0 + 8); omega)
    (by have := bitAt_le_1 m1 1; have := bitAt_le_1 m1 (1 + 4); have := bitAt_le_1 m1 (1 + 8); omega)
    (by have := bitAt_le_1 m1 2; have := bitAt_le_1 m1 (2 + 4); have := bitAt_le_1 m1 (2 + 8); omega)
    (by have := bitAt_le_1 m1 3; have := bitAt_le_1 m1 (3 + 4); have := bitAt_le_1 m1 (3 + 8); omega)
    (by have := bitAt_le_1 m2 0; have := bitAt_le_1 m2 (0 + 4); have := bitAt_le_1 m2 (0 + 8); omega)
    (by have := bitAt_le_1 m2 1; have := bitAt_le_1 m2 (1 + 4); have := bitAt_le_1 m2 (1 + 8); omega)
    (by have := bitAt_le_1 m2 2; have := bitAt_le_1 m2 (2 + 4); have := bitAt_le_1 m2 (2 + 8); omega)
    (by have := bitAt_le_1 m2 3; have := bitAt_le_1 m2 (3 + 4); have := bitAt_le_1 m2 (3 + 8); omega)
  have hcast : ∀ b : Bool, (↑(if b then (1 : Nat) else 0) : Int) = (if b then (1 : Int) else 0) := by
    intro b; cases b <;> rfl
  simp only [Int.natCast_add, hcast]
  exact congrArg (fun x => (0 : Int) - x) (congr (congrArg (· + ·) hs) ht)

/-- Symmetry of profileR12Score in (a, b): ensures BOTH (m1 in A_6) and (m2 in A_6) are covered! -/
theorem profileR12Score_comm (a b : C12Profile) : profileR12Score a b = profileR12Score b a := by
  unfold profileR12Score; grind

/-- UNIVERSAL PURE-KERNEL THEOREM:
    For EVERY admissible subset (m1, m2) of R_12 (all 5,440,527 admissible subsets out of 2^24,
    ZERO symmetry trust, ZERO native_decide), rawR12Score m1 m2 ≤ 18! -/
theorem r12_all_admissible_le_18 (m1 m2 : Nat) (h1 : m1 < 4096) (h2 : m2 < 4096)
    (hadm : isBasisFree6 m1 = true ∨ isBasisFree6 m2 = true) :
    rawR12Score m1 m2 ≤ 18 := by
  rw [rawR12Score_eq_profile]
  have hlookup : ∀ a b,
      profTreeMem a (packKey a) treeA24 = true →
      profTreeMem b (packKey b) treeP123 = true →
      profileR12Score a b ≤ 18 := by
    intro a b ha hb
    have h1' : profTreeAll (fun x => decide (profileR12Score a x ≤ 18)) treeP123 = true :=
      profTreeMem_all _ a (packKey a) treeA24 prof_pairs_all_le_18 ha
    have h2' : decide (profileR12Score a b ≤ 18) = true :=
      profTreeMem_all _ b (packKey b) treeP123 h1' hb
    exact of_decide_eq_true h2'
  have hA : ∀ m, m < 4096 → isBasisFree6 m = true →
      profTreeMem (circle12Profile m) (packKey (circle12Profile m)) treeA24 = true := by
    intro m hm hbf
    have h := checkPow2_sound checkA6Mask 12 0 m profA24_all_covered (Nat.zero_le m) hm
    simpa [checkA6Mask, hbf] using h
  have hP : ∀ m, m < 4096 →
      profTreeMem (circle12Profile m) (packKey (circle12Profile m)) treeP123 = true := by
    intro m hm
    exact checkPow2_sound checkP12Mask 12 0 m profP123_all_covered (Nat.zero_le m) hm
  cases hadm with
  | inl hbf1 => exact hlookup _ _ (hA m1 h1 hbf1) (hP m2 h2)
  | inr hbf2 => rw [profileR12Score_comm]; exact hlookup _ _ (hA m2 h2 hbf2) (hP m1 h1)

/-! ## 3. Master Sub-Probe Marginal Coupling Theorem (27/40) & 3-Line R_6 T_6-Obstruction (49/72) -/

/-- Algebraic Master Coupling Theorem (Theorem 1):
    If 480*d + E_S8 + E_T6 ≤ 306 and -(E_S8 + E_T6) ≤ 18, then 40*d ≤ 27 (i.e. d ≤ 27/40). -/
theorem master_subprobe_coupling_27_40 (d480 E_S8 E_T6 : Int)
    (hF4 : d480 + E_S8 + E_T6 ≤ 306)
    (hR12 : -(E_S8 + E_T6) ≤ 18) :
    d480 ≤ 324 := by
  omega

/-- Algebraic Pure T_6 Coupling Theorem (Theorem 3):
    If 144*d + E_T6 ≤ 98 and -E_T6 ≤ 0, then 144*d ≤ 98 (i.e. d ≤ 49/72). -/
theorem pure_t6_coupling_49_72 (d144 E_T6 : Int)
    (hF4 : d144 + E_T6 ≤ 98)
    (hR6 : -E_T6 ≤ 0) :
    d144 ≤ 98 := by
  omega

/-- 3-Line Hand Proof of the R_6 T_6-Obstruction (Theorem 3):
    For any a1 + a2 ≤ 3 and b1, b2 ∈ {0,1,2,3}, #{(ai,bj) = {2,2}} ≤ #{(ai,bj) ∈ {{0,2},{1,2}}}. -/
def t6Thm3W (p q : Nat) : Int :=
  match p, q with
  | 0, 2 | 2, 0 | 1, 2 | 2, 1 => 1
  | 2, 2 => -1
  | _, _ => 0

theorem r6_t6_obstruction_hand_proof (a1 a2 b1 b2 : Nat)
    (hsum : a1 + a2 ≤ 3) (hb1 : b1 ≤ 3) (hb2 : b2 ≤ 3) :
    -(t6Thm3W a1 b1 + t6Thm3W a1 b2 + t6Thm3W a2 b1 + t6Thm3W a2 b2) ≤ 0 := by
  have hcheck : ∀ x1 x2 y1 y2 : Fin 4, x1.val + x2.val ≤ 3 →
      -(t6Thm3W x1.val y1.val + t6Thm3W x1.val y2.val + t6Thm3W x2.val y1.val + t6Thm3W x2.val y2.val) ≤ 0 := by
    decide
  exact hcheck ⟨a1, by omega⟩ ⟨a2, by omega⟩ ⟨b1, by omega⟩ ⟨b2, by omega⟩ hsum

/-! ## 4. Exact 12-Periodic Chebyshev-II Recurrence, KS Obstruction & Harmonic Dimensional Lifting -/

/-- Exact even Chebyshev-II recurrence U_{2k}(sqrt(c)) for 4c ∈ {0, 1, 2, 3} (c ∈ {0, 1/4, 1/2, 3/4}). -/
def chebU2k (c4 : Int) : Nat → Int
  | 0 => 1
  | 1 => c4 - 1
  | k + 2 => (c4 - 2) * chebU2k c4 (k + 1) - chebU2k c4 k

theorem chebU2k_period12_step (c4 : Int) (hc : c4 = 0 ∨ c4 = 1 ∨ c4 = 2 ∨ c4 = 3) :
    ∀ k : Nat, chebU2k c4 (k + 12) = chebU2k c4 k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rcases hc with rfl | rfl | rfl | rfl <;> rfl
    | 1 => rcases hc with rfl | rfl | rfl | rfl <;> rfl
    | m + 2 =>
      change (c4 - 2) * chebU2k c4 (m + 1 + 12) - chebU2k c4 (m + 12) =
             (c4 - 2) * chebU2k c4 (m + 1) - chebU2k c4 m
      rw [ih (m + 1) (by omega), ih m (by omega)]

/-- General Kochen-Specker Measure Obstruction (Theorem 4a):
    In an r-regular d-uniform hypergraph with n rays, m bases (d*m = r*n), if no hitting set T
    of size n/d exists (KS property: r*|T| > m), then any basis-avoiding M satisfies d*|M| ≤ (d-1)*n - d.
    Wait: more directly, if r*t ≥ m + 1 and d*m = r*n with r ≥ 1, then d*(n - t) ≤ (d-1)*n - d?
    Wait: r*t ≥ m + 1 => r*t > m = r*n/d => d*t > n => t ≥ n/d + 1 (when d | n)!
    So |M| = n - t ≤ n - (n/d + 1) = (d-1)*n/d - 1! -/
theorem ks_measure_obstruction (n m r d t : Nat)
    (hd : d > 0) (hreg : d * m = r * n) (hks : r * t > m) (hdiv : d ∣ n) :
    d * (n - t) ≤ (d - 1) * n - d := by
  obtain ⟨q, rfl⟩ := hdiv
  have h1 : r * (d * t) > r * (d * q) := by
    have : d * (r * t) > d * m := Nat.mul_lt_mul_of_pos_left hks hd
    rw [hreg] at this
    calc r * (d * t) = d * (r * t) := by rw [Nat.mul_left_comm]
      _ > r * (d * q) := this
  have h2 : d * t > d * q := Nat.lt_of_mul_lt_mul_left h1
  have h3 : t > q := Nat.lt_of_mul_lt_mul_left h2
  have h4 : t ≥ q + 1 := h3
  have h5 : d * q - t ≤ d * q - (q + 1) := Nat.sub_le_sub_left h4 (d * q)
  have h6 : d * (d * q - t) ≤ d * (d * q - (q + 1)) := Nat.mul_le_mul_left d h5
  have h7 : d * (d * q - (q + 1)) ≤ (d - 1) * (d * q) - d := by
    cases d with
    | zero => omega
    | succ d' =>
      cases q with
      | zero => simp
      | succ q' =>
        have hsub : (d' + 1) * (q' + 1) - (q' + 2) = d' * (q' + 1) - 1 := by
          have : (d' + 1) * (q' + 1) = d' * (q' + 1) + 1 * (q' + 1) := Nat.add_mul d' 1 (q' + 1)
          rw [Nat.one_mul] at this
          omega
        rw [hsub]
        have hmul : (d' + 1) * (d' * (q' + 1) - 1) = (d' + 1) * (d' * (q' + 1)) - (d' + 1) * 1 :=
          Nat.mul_sub_left_distrib (d' + 1) (d' * (q' + 1)) 1
        rw [Nat.mul_one] at hmul
        have hcomm : (d' + 1) * (d' * (q' + 1)) = d' * ((d' + 1) * (q' + 1)) := by
          rw [Nat.mul_left_comm]
        simp only [Nat.add_sub_cancel]
        omega
  exact Nat.le_trans h6 h7

/-- Harmonic Dimensional Lifting Inequality (Theorem 4c, scaled to integers with denominator D > 0):
    From f(0) ≤ M*d and f(0) ≥ d^2 - (d - d^2)/(n - 1), multiplying by (n-1)*D yields
    n * d ≤ D + (n - 1) * M (i.e. d/D ≤ (1 + (n-1)*(M/D))/n)! -/
theorem harmonic_dimensional_lifting (n D d M f0 : Int)
    (hn : n ≥ 2) (hd : d > 0)
    (hslice : D * f0 ≤ M * d)
    (hharm : (n - 1) * (D * f0) ≥ (n - 1) * (d * d) - d * (D - d)) :
    n * d ≤ D + (n - 1) * M := by
  have h1 : (n - 1) * (d * d) - d * (D - d) ≤ (n - 1) * (M * d) := by
    have hmul : (n - 1) * (D * f0) ≤ (n - 1) * (M * d) := Int.mul_le_mul_of_nonneg_left hslice (by omega)
    exact Int.le_trans hharm hmul
  have h2 : d * (n * d - D - (n - 1) * M) ≤ 0 := by
    have heq : d * (n * d - D - (n - 1) * M) = ((n - 1) * (d * d) - d * (D - d)) - (n - 1) * (M * d) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have ha : d * (n * d) = (n - 1) * (d * d) + d * d := by
        rw [← Int.mul_assoc, Int.mul_comm d n, Int.mul_assoc]
        have := Int.sub_mul n 1 (d * d); omega
      have hb : d * ((n - 1) * M) = (n - 1) * (M * d) := by
        rw [← Int.mul_assoc, Int.mul_comm d (n - 1), Int.mul_assoc, Int.mul_comm d M]
      omega
    omega
  by_cases hle : n * d ≤ D + (n - 1) * M
  · exact hle
  · have hpos : n * d - D - (n - 1) * M > 0 := by omega
    have hmulpos : d * (n * d - D - (n - 1) * M) > 0 := Int.mul_pos hd hpos
    omega

/-! ## 5. Exact Primal Tightness Witness Verification (Theorem 2: d = 27/40 Tight!) -/

def pop24 (m : Nat) : Nat :=
  (List.range 24).foldl (fun acc i => acc + bitAt m i) 0

def f4Admissible (m : Nat) : Bool :=
  f4Bases.all (fun (i, j, k, l) => !(bitAt m i == 1 && bitAt m j == 1 && bitAt m k == 1 && bitAt m l == 1))

def f4S8Count (m u v : Nat) : Nat :=
  f4S8.foldl (fun acc ((a0, a1, a2, a3), (b0, b1, b2, b3)) =>
    let t1 := c4Type (bitAt m a0 + 2 * bitAt m a1 + 4 * bitAt m a2 + 8 * bitAt m a3)
    let t2 := c4Type (bitAt m b0 + 2 * bitAt m b1 + 4 * bitAt m b2 + 8 * bitAt m b3)
    let lo := min t1 t2; let hi := max t1 t2
    acc + (if lo == u && hi == v then 1 else 0)) 0

def f4T6Count (m p q : Nat) : Nat :=
  f4T6.foldl (fun acc ((a0, a1, a2), (b0, b1, b2)) =>
    let s1 := bitAt m a0 + bitAt m a1 + bitAt m a2
    let s2 := bitAt m b0 + bitAt m b1 + bitAt m b2
    let lo := min s1 s2; let hi := max s1 s2
    acc + (if lo == p && hi == q then 1 else 0)) 0

def r12S8Count (m1 m2 u v : Nat) : Nat :=
  let p1 := circle12Profile m1; let p2 := circle12Profile m2
  if u == v then (c4Of p1 u * c4Of p2 u).toNat
  else (c4Of p1 u * c4Of p2 v + c4Of p1 v * c4Of p2 u).toNat

def r12T6Count (m1 m2 p q : Nat) : Nat :=
  let p1 := circle12Profile m1; let p2 := circle12Profile m2
  if p == q then (c3Of p1 p * c3Of p2 p).toNat
  else (c3Of p1 p * c3Of p2 q + c3Of p1 q * c3Of p2 p).toNat

/-- Exact primal witness (scaled by 20):
    F_4: 8 * (0xafebc8, pop=15) + 12 * (0xefef68, pop=17) -> sum pop = 324 -> 324/(20*24) = 27/40!
    R_12: 5*(0x03c,0xfff) + 1*(0xc0c,0xfff) + 5*(0x03f,0x1ff) + 9*(0x03f,0x7ff) -> sum pop = 324 -> 27/40!
    AND ALL 15 S_8 marginals and ALL 10 T_6 marginals match IDENTICALLY! -/
theorem primal_witness_27_40_exact :
    f4Admissible 0xafebc8 = true ∧ f4Admissible 0xefef68 = true ∧
    isBasisFree6 0x03c = true ∧ isBasisFree6 0xc0c = true ∧ isBasisFree6 0x03f = true ∧
    8 * pop24 0xafebc8 + 12 * pop24 0xefef68 = 324 ∧
    5 * (pop24 0x03c + pop24 0xfff) + 1 * (pop24 0xc0c + pop24 0xfff) +
    5 * (pop24 0x03f + pop24 0x1ff) + 9 * (pop24 0x03f + pop24 0x7ff) = 324 ∧
    ((List.range 6).all fun u => (List.range 6).all fun v =>
      if u ≤ v then
        8 * f4S8Count 0xafebc8 u v + 12 * f4S8Count 0xefef68 u v ==
        5 * r12S8Count 0x03c 0xfff u v + 1 * r12S8Count 0xc0c 0xfff u v +
        5 * r12S8Count 0x03f 0x1ff u v + 9 * r12S8Count 0x03f 0x7ff u v
      else true) = true ∧
    ((List.range 4).all fun p => (List.range 4).all fun q =>
      if p ≤ q then
        8 * f4T6Count 0xafebc8 p q + 12 * f4T6Count 0xefef68 p q ==
        5 * r12T6Count 0x03c 0xfff p q + 1 * r12T6Count 0xc0c 0xfff p q +
        5 * r12T6Count 0x03f 0x1ff p q + 9 * r12T6Count 0x03f 0x7ff p q
      else true) = true := by
  decide

end S3SubprobeDuality

#print axioms S3SubprobeDuality.f4_all_bases_orthogonal
#print axioms S3SubprobeDuality.f4_all_s8_o4_congruent
#print axioms S3SubprobeDuality.f4_all_t6_o4_congruent
#print axioms S3SubprobeDuality.r12_all_admissible_le_18
#print axioms S3SubprobeDuality.master_subprobe_coupling_27_40
#print axioms S3SubprobeDuality.r6_t6_obstruction_hand_proof
#print axioms S3SubprobeDuality.chebU2k_period12_step
#print axioms S3SubprobeDuality.ks_measure_obstruction
#print axioms S3SubprobeDuality.harmonic_dimensional_lifting
#print axioms S3SubprobeDuality.primal_witness_27_40_exact
