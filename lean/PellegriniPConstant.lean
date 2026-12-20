/-!
# PellegriniPConstant: Pure-Init Lean 4.36.0 Verification

Formal verification of exact algebraic identities, finite-field actions,
non-abelian special 2-group structure, Q_8 matrix relations, p = 43
free class-2 actions, GR(2^e, 6) Hensel/Graeffe lifts, and universal
2I ≅ SL_2(5) unit-determinant identities for the resolution of
Pellegrini (2017) Conjectures 1 and 2 on irreducible p-constant characters.

Author: Lluis Eriksson
Dependencies: Lean 4.36.0 core Init only (zero Mathlib).
-/

namespace PellegriniPConstant

set_option maxRecDepth 8000

/-! ## Section 1: F_64 arithmetic via x^6 + x + 1 (mod = 67) -/

def f64Mod : Nat := 67

def f64MulAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, a, b, acc =>
      let acc' := if b &&& 1 == 1 then acc ^^^ a else acc
      let a1 := a <<< 1
      let a' := if a1 &&& 64 == 64 then a1 ^^^ f64Mod else a1
      f64MulAux k a' (b >>> 1) acc'

def f64Mul (a b : Nat) : Nat := f64MulAux 6 a b 0

def f64PowAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, base, e, acc =>
      let acc' := if e &&& 1 == 1 then f64Mul acc base else acc
      f64PowAux k (f64Mul base base) (e >>> 1) acc'

def f64Pow (a e : Nat) : Nat := f64PowAux 7 a e 1

def polyDeg (a : Nat) : Nat :=
  let rec go (n fuel : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | f + 1 => if n <= 1 then 0 else 1 + go (n >>> 1) f
  go a 10

def polyModF2 (a b : Nat) : Nat :=
  let db := polyDeg b
  let rec go (cur fuel : Nat) : Nat :=
    match fuel with
    | 0 => cur
    | f + 1 =>
        if cur == 0 then 0
        else
          let dc := polyDeg cur
          if dc < db then cur
          else go (cur ^^^ (b <<< (dc - db))) f
  go a 10

def beta64 : Nat := 2
def zeta64 : Nat := 24
def omega64 : Nat := 59
def zeta64_5 : Nat := f64Pow zeta64 5
def beta64_5 : Nat := f64Pow beta64 5

def actA (x : Nat) : Nat := f64Mul zeta64 x
def actB (x : Nat) : Nat := f64Mul beta64 (f64Pow x 4)

def iterFn (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iterFn f k (f x)

def actWord (i j x : Nat) : Nat := iterFn actA i (iterFn actB j x)

def f64IrredBool : Bool :=
  (List.range 14).all fun t => polyModF2 f64Mod (t + 2) != 0

theorem f64_irred_no_small_divisor : f64IrredBool = true := by decide

theorem f64_primitive_orders :
    f64Pow beta64 63 = 1 ∧
    f64Pow beta64 21 = omega64 ∧
    omega64 ≠ 1 ∧
    f64Pow beta64 9 = zeta64 ∧
    zeta64 ≠ 1 ∧
    f64Pow zeta64 7 = 1 ∧
    f64Pow omega64 3 = 1 := by decide

theorem ord21_2_eq_6 :
    (2 ^ 6) % 21 = 1 ∧
    ((List.range 5).all fun k => (2 ^ (k + 1)) % 21 != 1) = true := by decide

def g1RelationsBool : Bool :=
  (List.range 64).all fun x =>
    actWord 7 0 x == x &&
    actWord 0 9 x == x &&
    actB (actA x) == actWord 4 1 x

theorem g1_group_relations : g1RelationsBool = true := by decide

/-- Helper for bounded quantifier over Fin 63 without large recursion depth. -/
def allNonzero64 (f : Nat → Bool) : Bool :=
  let rec go (x : Nat) : Bool :=
    match x with
    | 0 => true
    | n + 1 => f (n + 1) && go n
  go 63

/-- Since actWord i j x = c_{i,j} * x^{4^{j % 3}}, FPF on F_64^\times is equivalent
    to checking that for every (i, j) ≠ (0, 0), either j % 3 = 0 and c_{i,j} ≠ 1,
    or j % 3 ∈ {1, 2} and no x ∈ F_64^\times satisfies x^{4^{j%3}-1} = c_{i,j}^{-1},
    which we check directly across all 63 nonzero elements of F_64 for each j separately. -/
def g1FpfAtJ (j : Nat) : Bool :=
  let bj := iterFn actB j 1
  let e := j % 3
  (List.range 7).all fun i =>
    if i == 0 && j == 0 then true
    else
      let c := iterFn actA i bj
      allNonzero64 fun x =>
        let xp := if e == 0 then x else if e == 1 then f64Pow x 4 else f64Pow x 16
        f64Mul c xp != x

theorem g1_fpf_j0 : g1FpfAtJ 0 = true := by decide
theorem g1_fpf_j1 : g1FpfAtJ 1 = true := by decide
theorem g1_fpf_j2 : g1FpfAtJ 2 = true := by decide
theorem g1_fpf_j3 : g1FpfAtJ 3 = true := by decide
theorem g1_fpf_j4 : g1FpfAtJ 4 = true := by decide
theorem g1_fpf_j5 : g1FpfAtJ 5 = true := by decide
theorem g1_fpf_j6 : g1FpfAtJ 6 = true := by decide
theorem g1_fpf_j7 : g1FpfAtJ 7 = true := by decide
theorem g1_fpf_j8 : g1FpfAtJ 8 = true := by decide

theorem g1_fpf_all : (List.range 9).all g1FpfAtJ = true := by
  simp [List.range, List.range.loop, g1_fpf_j0, g1_fpf_j1, g1_fpf_j2,
        g1_fpf_j3, g1_fpf_j4, g1_fpf_j5, g1_fpf_j6, g1_fpf_j7, g1_fpf_j8]

/-! ## Section 2: G_3 non-abelian special 2-group P of order 2^12 -/

def pMul (x1 u1 x2 u2 : Nat) : Nat × Nat :=
  (x1 ^^^ x2, u1 ^^^ u2 ^^^ f64Mul x1 (f64Pow x2 4))

def actAU (u : Nat) : Nat := f64Mul zeta64_5 u
def actBU (u : Nat) : Nat := f64Mul beta64_5 (f64Pow u 4)
def actWordU (i j u : Nat) : Nat := iterFn actAU i (iterFn actBU j u)

theorem g3_nonabelian_witness :
    pMul 1 0 zeta64 0 ≠ pMul zeta64 0 1 0 ∧
    (pMul 1 0 zeta64 0).2 ^^^ (pMul zeta64 0 1 0).2 = 14 := by decide

theorem g3_automorphism_identities :
    f64Mul zeta64 (f64Pow zeta64 4) = zeta64_5 ∧
    f64Mul beta64 (f64Pow beta64 4) = beta64_5 ∧
    f64Pow zeta64_5 7 = 1 ∧
    zeta64_5 ≠ 1 ∧
    f64Pow beta64_5 21 = f64Pow omega64 2 ∧
    f64Pow omega64 2 ≠ 1 := by decide

def g3URelationsBool : Bool :=
  (List.range 64).all fun u =>
    actWordU 7 0 u == u &&
    actWordU 0 9 u == u &&
    actBU (actAU u) == actWordU 4 1 u

theorem g3_u_relations : g3URelationsBool = true := by decide

def g3UFpfAtJ (j : Nat) : Bool :=
  let bj := iterFn actBU j 1
  let e := j % 3
  (List.range 7).all fun i =>
    if i == 0 && j == 0 then true
    else
      let c := iterFn actAU i bj
      allNonzero64 fun u =>
        let up := if e == 0 then u else if e == 1 then f64Pow u 4 else f64Pow u 16
        f64Mul c up != u

theorem g3_ufpf_j0 : g3UFpfAtJ 0 = true := by decide
theorem g3_ufpf_j1 : g3UFpfAtJ 1 = true := by decide
theorem g3_ufpf_j2 : g3UFpfAtJ 2 = true := by decide
theorem g3_ufpf_j3 : g3UFpfAtJ 3 = true := by decide
theorem g3_ufpf_j4 : g3UFpfAtJ 4 = true := by decide
theorem g3_ufpf_j5 : g3UFpfAtJ 5 = true := by decide
theorem g3_ufpf_j6 : g3UFpfAtJ 6 = true := by decide
theorem g3_ufpf_j7 : g3UFpfAtJ 7 = true := by decide
theorem g3_ufpf_j8 : g3UFpfAtJ 8 = true := by decide

theorem g3_u_fpf_all : (List.range 9).all g3UFpfAtJ = true := by
  simp [List.range, List.range.loop, g3_ufpf_j0, g3_ufpf_j1, g3_ufpf_j2,
        g3_ufpf_j3, g3_ufpf_j4, g3_ufpf_j5, g3_ufpf_j6, g3_ufpf_j7, g3_ufpf_j8]

def g3POrderBool : Bool :=
  allNonzero64 fun x =>
    let x5 := f64Mul x (f64Pow x 4)
    let sq := pMul x 0 x 0
    x5 != 0 && sq.1 == 0 && sq.2 == x5 && pMul sq.1 sq.2 sq.1 sq.2 == (0, 0)

theorem g3_p_orders_all : g3POrderBool = true := by decide

/-! ## Section 3: Universal Q_8 relations and G_2 = (C_9^2 x C_3^2) rtimes Q_8 -/

structure Mat2 (α : Type) where
  a11 : α
  a12 : α
  a21 : α
  a22 : α
deriving DecidableEq, Repr

def m2MulZ (A B : Mat2 Int) : Mat2 Int :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21,
   A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21,
   A.a21 * B.a12 + A.a22 * B.a22⟩

def m2DetMinusIZ (A : Mat2 Int) : Int :=
  (A.a11 - 1) * (A.a22 - 1) - A.a12 * A.a21

def phiI (a b : Int) : Mat2 Int := ⟨a, b, b, -a⟩
def phiJ : Mat2 Int := ⟨0, -1, 1, 0⟩
def phiK (a b : Int) : Mat2 Int := ⟨b, -a, -a, -b⟩

/-- Universal Q_8 determinant identity over Int: if a^2 + b^2 + 1 ≡ 0 (mod m),
    then det(Phi(g) - I) ≡ 2 (mod m) for g ∈ {±i, ±j, ±k}, and det(-I - I) = 4. -/
theorem q8_det_formula_universal (a b m : Int) (h : m ∣ (a * a + b * b + 1)) :
    m ∣ (m2DetMinusIZ (phiI a b) - 2) ∧
    m ∣ (m2DetMinusIZ phiJ - 2) ∧
    m ∣ (m2DetMinusIZ (phiK a b) - 2) ∧
    m2DetMinusIZ ⟨-1, 0, 0, -1⟩ = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : m2DetMinusIZ (phiI a b) - 2 = -(a * a + b * b + 1) := by
      simp [m2DetMinusIZ, phiI]; grind
    rw [heq]; exact Int.dvd_neg.mpr h
  · have heq : m2DetMinusIZ phiJ - 2 = 0 := by
      simp [m2DetMinusIZ, phiJ]
    rw [heq]; exact Int.dvd_zero m
  · have heq : m2DetMinusIZ (phiK a b) - 2 = -(a * a + b * b + 1) := by
      simp [m2DetMinusIZ, phiK]; grind
    rw [heq]; exact Int.dvd_neg.mpr h
  · simp [m2DetMinusIZ]

/-- Universal Q_8 defining relations mod m when m ∣ a^2 + b^2 + 1. -/
theorem q8_relations_universal (a b m : Int) (h : m ∣ (a * a + b * b + 1)) :
    m ∣ ((m2MulZ (phiI a b) (phiI a b)).a11 + 1) ∧
    m ∣ ((m2MulZ (phiI a b) (phiI a b)).a22 + 1) ∧
    (m2MulZ (phiI a b) (phiI a b)).a12 = 0 ∧
    (m2MulZ (phiI a b) (phiI a b)).a21 = 0 ∧
    m2MulZ phiJ phiJ = ⟨-1, 0, 0, -1⟩ ∧
    m2MulZ (phiI a b) phiJ = phiK a b ∧
    (m2MulZ phiJ (phiI a b)).a11 = -(phiK a b).a11 ∧
    (m2MulZ phiJ (phiI a b)).a12 = -(phiK a b).a12 ∧
    (m2MulZ phiJ (phiI a b)).a21 = -(phiK a b).a21 ∧
    (m2MulZ phiJ (phiI a b)).a22 = -(phiK a b).a22 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (m2MulZ (phiI a b) (phiI a b)).a11 + 1 = a * a + b * b + 1 := by
      simp [m2MulZ, phiI]
    rw [this]; exact h
  · have : (m2MulZ (phiI a b) (phiI a b)).a22 + 1 = a * a + b * b + 1 := by
      simp [m2MulZ, phiI]; grind
    rw [this]; exact h
  · simp [m2MulZ, phiI]; grind
  · simp [m2MulZ, phiI]; grind
  · simp [m2MulZ, phiJ]
  · simp [m2MulZ, phiI, phiJ, phiK]
  · simp [m2MulZ, phiI, phiJ, phiK]
  · simp [m2MulZ, phiI, phiJ, phiK]
  · simp [m2MulZ, phiI, phiJ, phiK]
  · simp [m2MulZ, phiI, phiJ, phiK]

def m2Mod (A : Mat2 Int) (m : Int) : Mat2 Int :=
  ⟨A.a11 % m, A.a12 % m, A.a21 % m, A.a22 % m⟩

def g2Mats : List (Mat2 Int) :=
  let pi := m2Mod (phiI 1 4) 9
  let pj := m2Mod phiJ 9
  let pk := m2Mod (phiK 1 4) 9
  let neg (M : Mat2 Int) : Mat2 Int := m2Mod ⟨-M.a11, -M.a12, -M.a21, -M.a22⟩ 9
  [⟨8, 0, 0, 8⟩, pi, neg pi, pj, neg pj, pk, neg pk]

def g2DetUnitBool : Bool :=
  g2Mats.all fun M =>
    let d := m2DetMinusIZ M % 9
    d == 2 || d == 4

theorem g2_q8_det_unit : g2DetUnitBool = true := by decide

def g2FpfBool : Bool :=
  g2Mats.all fun M =>
    (List.range 9).all fun x =>
      (List.range 9).all fun y =>
        if x == 0 && y == 0 then true
        else
          let x' := (M.a11 * Int.ofNat x + M.a12 * Int.ofNat y) % 9
          let y' := (M.a21 * Int.ofNat x + M.a22 * Int.ofNat y) % 9
          x' != Int.ofNat x || y' != Int.ofNat y

theorem g2_q8_fpf_all : g2FpfBool = true := by decide

/-! ## Section 4: G_4 non-abelian odd-prime family (p = 43) -/

def p43 : Nat := 43
def z43 : Nat := 4
def w43 : Nat := 6

def natPowMod (a e m : Nat) : Nat :=
  match e with
  | 0 => 1 % m
  | k + 1 => (a * natPowMod a k m) % m

def det3MinusIMod (M : Array (Array Nat)) (p : Nat) : Nat :=
  let a := fun r c =>
    let v := M[r]![c]!
    if r == c then (v + p - 1) % p else v % p
  let t1 := (a 0 0 * ((a 1 1 * a 2 2 + p * p - a 1 2 * a 2 1) % p)) % p
  let t2 := (a 0 1 * ((a 1 0 * a 2 2 + p * p - a 1 2 * a 2 0) % p)) % p
  let t3 := (a 0 2 * ((a 1 0 * a 2 1 + p * p - a 1 1 * a 2 0) % p)) % p
  (t1 + p - t2 + t3) % p

def m3MulMod (A B : Array (Array Nat)) (p : Nat) : Array (Array Nat) :=
  #[#[ (A[0]![0]! * B[0]![0]! + A[0]![1]! * B[1]![0]! + A[0]![2]! * B[2]![0]!) % p,
       (A[0]![0]! * B[0]![1]! + A[0]![1]! * B[1]![1]! + A[0]![2]! * B[2]![1]!) % p,
       (A[0]![0]! * B[0]![2]! + A[0]![1]! * B[1]![2]! + A[0]![2]! * B[2]![2]!) % p ],
    #[ (A[1]![0]! * B[0]![0]! + A[1]![1]! * B[1]![0]! + A[1]![2]! * B[2]![0]!) % p,
       (A[1]![0]! * B[0]![1]! + A[1]![1]! * B[1]![1]! + A[1]![2]! * B[2]![1]!) % p,
       (A[1]![0]! * B[0]![2]! + A[1]![1]! * B[1]![2]! + A[1]![2]! * B[2]![2]!) % p ],
    #[ (A[2]![0]! * B[0]![0]! + A[2]![1]! * B[1]![0]! + A[2]![2]! * B[2]![0]!) % p,
       (A[2]![0]! * B[0]![1]! + A[2]![1]! * B[1]![1]! + A[2]![2]! * B[2]![1]!) % p,
       (A[2]![0]! * B[0]![2]! + A[2]![1]! * B[1]![2]! + A[2]![2]! * B[2]![2]!) % p ]]

def m3Id : Array (Array Nat) := #[#[1, 0, 0], #[0, 1, 0], #[0, 0, 1]]

def m3PowMod (A : Array (Array Nat)) : Nat → Nat → Array (Array Nat)
  | 0, _ => m3Id
  | k + 1, p => m3MulMod A (m3PowMod A k p) p

def g4A1 : Array (Array Nat) := #[#[z43, 0, 0], #[0, natPowMod z43 2 p43, 0], #[0, 0, natPowMod z43 4 p43]]
def g4B1 : Array (Array Nat) := #[#[0, 0, w43], #[1, 0, 0], #[0, 1, 0]]
def g4A2 : Array (Array Nat) := #[#[natPowMod z43 3 p43, 0, 0], #[0, natPowMod z43 6 p43, 0], #[0, 0, natPowMod z43 5 p43]]
def g4B2 : Array (Array Nat) := #[#[0, 0, natPowMod w43 2 p43], #[1, 0, 0], #[0, 1, 0]]

def g4P43CheckBool : Bool :=
  m3PowMod g4A1 7 p43 == m3Id &&
  m3PowMod g4B1 9 p43 == m3Id &&
  m3MulMod g4B1 g4A1 p43 == m3MulMod (m3PowMod g4A1 4 p43) g4B1 p43 &&
  m3PowMod g4A2 7 p43 == m3Id &&
  m3PowMod g4B2 9 p43 == m3Id &&
  m3MulMod g4B2 g4A2 p43 == m3MulMod (m3PowMod g4A2 4 p43) g4B2 p43 &&
  (List.range 7).all fun i =>
    (List.range 9).all fun j =>
      if i == 0 && j == 0 then true
      else
        det3MinusIMod (m3MulMod (m3PowMod g4A1 i p43) (m3PowMod g4B1 j p43) p43) p43 != 0 &&
        det3MinusIMod (m3MulMod (m3PowMod g4A2 i p43) (m3PowMod g4B2 j p43) p43) p43 != 0

theorem g4_p43_fpf_both : g4P43CheckBool = true := by decide

/-! ## Section 5: Universal Hurwitz-icosian (2I ≅ SL_2(5)) unit identities for all p ≥ 7 -/

/-- Over Int, if m ∣ (φ^2 - φ - 1), then (3 - φ)(2 + φ) ≡ 5 (mod m),
    (2 - φ)(1 + φ) ≡ 1 (mod m), and φ^2 + (φ - 1)^2 + 1 ≡ 4 (mod m). -/
theorem icosian_unit_identities (phi m : Int) (h : m ∣ (phi * phi - phi - 1)) :
    m ∣ ((3 - phi) * (2 + phi) - 5) ∧
    m ∣ ((2 - phi) * (1 + phi) - 1) ∧
    m ∣ (phi * phi + (phi - 1) * (phi - 1) + 1 - 4) := by
  refine ⟨?_, ?_, ?_⟩
  · have : (3 - phi) * (2 + phi) - 5 = -(phi * phi - phi - 1) := by grind
    rw [this]; exact Int.dvd_neg.mpr h
  · have : (2 - phi) * (1 + phi) - 1 = -(phi * phi - phi - 1) := by grind
    rw [this]; exact Int.dvd_neg.mpr h
  · have : phi * phi + (phi - 1) * (phi - 1) + 1 - 4 = 2 * (phi * phi - phi - 1) := by grind
    rw [this]; exact Int.dvd_mul_of_dvd_right h

/-- For every integer p ≥ 7, none of 1, 2, 3, 4, 5 is divisible by p. -/
theorem no_small_dvd_ge7 (p : Nat) (hp : 7 ≤ p) :
    ¬ (p ∣ 1) ∧ ¬ (p ∣ 2) ∧ ¬ (p ∣ 3) ∧ ¬ (p ∣ 4) ∧ ¬ (p ∣ 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hd <;>
    have hle := Nat.le_of_dvd (by decide) hd <;> omega

/-! ## Section 6: Exact GR(2^e, 6) Graeffe lifts for e = 2, 3, 4 (pure functional Poly6) -/

structure Poly6 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
deriving DecidableEq, Repr

structure Monic6 where
  f0 : Nat
  f1 : Nat
  f2 : Nat
  f3 : Nat
  f4 : Nat
  f5 : Nat
deriving DecidableEq, Repr

def p6Add (a b : Poly6) (m : Nat) : Poly6 :=
  ⟨(a.c0 + b.c0) % m, (a.c1 + b.c1) % m, (a.c2 + b.c2) % m,
   (a.c3 + b.c3) % m, (a.c4 + b.c4) % m, (a.c5 + b.c5) % m⟩

def p6Scale (s : Nat) (a : Poly6) (m : Nat) : Poly6 :=
  ⟨(s * a.c0) % m, (s * a.c1) % m, (s * a.c2) % m,
   (s * a.c3) % m, (s * a.c4) % m, (s * a.c5) % m⟩

def p6Shift (a : Poly6) (f : Monic6) (m : Nat) : Poly6 :=
  let t := a.c5
  ⟨(m - (t * f.f0) % m) % m,
   (a.c0 + m - (t * f.f1) % m) % m,
   (a.c1 + m - (t * f.f2) % m) % m,
   (a.c2 + m - (t * f.f3) % m) % m,
   (a.c3 + m - (t * f.f4) % m) % m,
   (a.c4 + m - (t * f.f5) % m) % m⟩

def p6Mul (a b : Poly6) (f : Monic6) (m : Nat) : Poly6 :=
  let b1 := p6Shift b f m
  let b2 := p6Shift b1 f m
  let b3 := p6Shift b2 f m
  let b4 := p6Shift b3 f m
  let b5 := p6Shift b4 f m
  let acc0 := p6Scale a.c0 b m
  let acc1 := p6Add acc0 (p6Scale a.c1 b1 m) m
  let acc2 := p6Add acc1 (p6Scale a.c2 b2 m) m
  let acc3 := p6Add acc2 (p6Scale a.c3 b3 m) m
  let acc4 := p6Add acc3 (p6Scale a.c4 b4 m) m
  p6Add acc4 (p6Scale a.c5 b5 m) m

def p6PowAux : Nat → Poly6 → Poly6 → Monic6 → Nat → Nat → Poly6
  | 0, _, acc, _, _, _ => acc
  | k + 1, base, acc, f, m, e =>
      let acc' := if e % 2 == 1 then p6Mul acc base f m else acc
      p6PowAux k (p6Mul base base f m) acc' f m (e / 2)

def p6Pow (a : Poly6) (f : Monic6) (m e : Nat) : Poly6 :=
  p6PowAux 7 a ⟨1, 0, 0, 0, 0, 0⟩ f m e

def p6EvalMonic (f : Monic6) (xv : Poly6) (m : Nat) : Poly6 :=
  let p0 : Poly6 := ⟨1, 0, 0, 0, 0, 0⟩
  let p1 := xv
  let p2 := p6Mul p1 xv f m
  let p3 := p6Mul p2 xv f m
  let p4 := p6Mul p3 xv f m
  let p5 := p6Mul p4 xv f m
  let p6 := p6Mul p5 xv f m
  let s0 := p6Scale f.f0 p0 m
  let s1 := p6Add s0 (p6Scale f.f1 p1 m) m
  let s2 := p6Add s1 (p6Scale f.f2 p2 m) m
  let s3 := p6Add s2 (p6Scale f.f3 p3 m) m
  let s4 := p6Add s3 (p6Scale f.f4 p4 m) m
  let s5 := p6Add s4 (p6Scale f.f5 p5 m) m
  p6Add s5 p6 m

def checkGRLift (f : Monic6) (m : Nat) : Bool :=
  let y : Poly6 := ⟨0, 1, 0, 0, 0, 0⟩
  let y2 : Poly6 := ⟨0, 0, 1, 0, 0, 0⟩
  p6Pow y f m 63 == ⟨1, 0, 0, 0, 0, 0⟩ &&
  p6EvalMonic f y2 m == ⟨0, 0, 0, 0, 0, 0⟩

theorem gr_lift_e2 : checkGRLift ⟨1, 3, 0, 2, 0, 0⟩ 4 = true := by decide
theorem gr_lift_e3 : checkGRLift ⟨1, 7, 4, 6, 0, 0⟩ 8 = true := by decide
theorem gr_lift_e4 : checkGRLift ⟨1, 7, 12, 14, 8, 0⟩ 16 = true := by decide

/-! ## Section 7: Summary cardinalities theorem -/

theorem summary_orders_exact :
    64 * 63 = 4032 ∧
    81 * 9 * 8 = 5832 ∧
    4096 * 63 = 258048 ∧
    43 ^ 6 * 63 = 398245872087 ∧
    121 * 120 = 14520 ∧
    7 ^ 4 * 120 = 288120 ∧
    4 ^ 6 * 2 ^ 6 * 63 = 16515072 := by decide

end PellegriniPConstant
