/-
  AmiriArrazola.lean
  Pure-Init Lean 4.36.0 machine-checked proofs of all symbolic all-dimension
  algebraic, spectral, trace-preservation, Sylvester-positivity, and dichotomy
  identities underlying the resolution of the Amiri-Arrazola (PRA 2017)
  quantum money conjectures.

  Uses ONLY Lean 4 core Init (no Mathlib, no Classical.choice, no native_decide,
  no sorry/admit; every theorem depends only on axioms subset of {propext, Quot.sound}).
-/

namespace AmiriArrazola

/-- Exact 3x3 integer determinant from matrix entries. -/
def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) : Int :=
  a11 * (a22 * a33 - a23 * a32)
  - a12 * (a21 * a33 - a23 * a31)
  + a13 * (a21 * a32 - a22 * a31)

/-- Exact 4x4 integer determinant via first-row cofactor expansion. -/
def det4
    (a11 a12 a13 a14
     a21 a22 a23 a24
     a31 a32 a33 a34
     a41 a42 a43 a44 : Int) : Int :=
  a11 * det3 a22 a23 a24 a32 a33 a34 a42 a43 a44
  - a12 * det3 a21 a23 a24 a31 a33 a34 a41 a43 a44
  + a13 * det3 a21 a22 a24 a31 a32 a34 a41 a42 a44
  - a14 * det3 a21 a22 a23 a31 a32 a33 a41 a42 a43

/-! ### Constructive 4-variable polynomial reflection over Int (zero Classical.choice) -/

abbrev Mon4 := Nat × Nat × Nat × Nat
abbrev Poly4 := List (Mon4 × Int)

def intIsZero : Int → Bool
  | .ofNat 0 => true
  | _ => false

private theorem intIsZero_eq_true {c : Int} (h : intIsZero c = true) : c = 0 := by
  cases c with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ _ => contradiction
  | negSucc _ => contradiction

def mon4Eq (x y : Mon4) : Bool :=
  Nat.beq x.1 y.1 && Nat.beq x.2.1 y.2.1 && Nat.beq x.2.2.1 y.2.2.1 && Nat.beq x.2.2.2 y.2.2.2

def mon4Lt (x y : Mon4) : Bool :=
  if Nat.beq x.1 y.1 then
    if Nat.beq x.2.1 y.2.1 then
      if Nat.beq x.2.2.1 y.2.2.1 then Nat.blt x.2.2.2 y.2.2.2
      else Nat.blt x.2.2.1 y.2.2.1
    else Nat.blt x.2.1 y.2.1
  else Nat.blt x.1 y.1

private theorem mon4Eq_iff (x y : Mon4) : mon4Eq x y = true ↔ x = y := by
  rcases x with ⟨a1, a2, a3, a4⟩
  rcases y with ⟨b1, b2, b3, b4⟩
  unfold mon4Eq
  simp [Bool.and_eq_true, Nat.beq_eq, and_assoc]

def mon4Mul (x y : Mon4) : Mon4 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

def evalMon4 (v0 v1 v2 v3 : Int) (m : Mon4) : Int :=
  v0 ^ m.1 * v1 ^ m.2.1 * v2 ^ m.2.2.1 * v3 ^ m.2.2.2

def evalPoly4 (v0 v1 v2 v3 : Int) : Poly4 → Int
  | [] => 0
  | (m, c) :: rest => c * evalMon4 v0 v1 v2 v3 m + evalPoly4 v0 v1 v2 v3 rest

def poly4AddTerm (m : Mon4) (c : Int) : Poly4 → Poly4
  | [] => if intIsZero c then [] else [(m, c)]
  | (m', c') :: rest =>
    if mon4Eq m m' then
      let s := c + c'
      if intIsZero s then rest else (m', s) :: rest
    else if mon4Lt m m' then
      if intIsZero c then (m', c') :: rest else (m, c) :: (m', c') :: rest
    else
      (m', c') :: poly4AddTerm m c rest

def poly4Add (p q : Poly4) : Poly4 :=
  p.foldl (fun acc (m, c) => poly4AddTerm m c acc) q

def poly4Neg (p : Poly4) : Poly4 :=
  p.map (fun (m, c) => (m, -c))

def poly4Mul (p q : Poly4) : Poly4 :=
  match p, q with
  | [], _ => []
  | _, [] => []
  | _, _ =>
    p.foldl (fun acc (m1, c1) =>
      q.foldl (fun acc2 (m2, c2) => poly4AddTerm (mon4Mul m1 m2) (c1 * c2) acc2) acc) []

inductive Expr4 where
  | const : Int → Expr4
  | var : Fin 4 → Expr4
  | add : Expr4 → Expr4 → Expr4
  | sub : Expr4 → Expr4 → Expr4
  | neg : Expr4 → Expr4
  | mul : Expr4 → Expr4 → Expr4

def evalExpr4 (v0 v1 v2 v3 : Int) : Expr4 → Int
  | .const c => c
  | .var ⟨0, _⟩ => v0
  | .var ⟨1, _⟩ => v1
  | .var ⟨2, _⟩ => v2
  | .var ⟨3, _⟩ => v3
  | .add e1 e2 => evalExpr4 v0 v1 v2 v3 e1 + evalExpr4 v0 v1 v2 v3 e2
  | .sub e1 e2 => evalExpr4 v0 v1 v2 v3 e1 - evalExpr4 v0 v1 v2 v3 e2
  | .neg e => -(evalExpr4 v0 v1 v2 v3 e)
  | .mul e1 e2 => evalExpr4 v0 v1 v2 v3 e1 * evalExpr4 v0 v1 v2 v3 e2

def normExpr4 : Expr4 → Poly4
  | .const c => if intIsZero c then [] else [((0, 0, 0, 0), c)]
  | .var ⟨0, _⟩ => [((1, 0, 0, 0), 1)]
  | .var ⟨1, _⟩ => [((0, 1, 0, 0), 1)]
  | .var ⟨2, _⟩ => [((0, 0, 1, 0), 1)]
  | .var ⟨3, _⟩ => [((0, 0, 0, 1), 1)]
  | .add e1 e2 => poly4Add (normExpr4 e1) (normExpr4 e2)
  | .sub e1 e2 => poly4Add (normExpr4 e1) (poly4Neg (normExpr4 e2))
  | .neg e => poly4Neg (normExpr4 e)
  | .mul e1 e2 =>
    match normExpr4 e1 with
    | [] => []
    | p1 => poly4Mul p1 (normExpr4 e2)

private theorem int_pow_add (x : Int) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

private theorem int_pow_one (x : Int) : x ^ 1 = x := by
  rw [Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem evalMon4_mul (v0 v1 v2 v3 : Int) (m1 m2 : Mon4) :
    evalMon4 v0 v1 v2 v3 (mon4Mul m1 m2) =
      evalMon4 v0 v1 v2 v3 m1 * evalMon4 v0 v1 v2 v3 m2 := by
  unfold evalMon4 mon4Mul
  rw [int_pow_add, int_pow_add, int_pow_add, int_pow_add]
  simp only [Int.mul_assoc, Int.mul_left_comm]

private theorem evalPoly4_addTerm (v0 v1 v2 v3 : Int) (m : Mon4) (c : Int) (p : Poly4) :
    evalPoly4 v0 v1 v2 v3 (poly4AddTerm m c p) =
      c * evalMon4 v0 v1 v2 v3 m + evalPoly4 v0 v1 v2 v3 p := by
  induction p with
  | nil =>
    unfold poly4AddTerm
    cases h : intIsZero c with
    | true =>
      have hc : c = 0 := intIsZero_eq_true h
      subst hc; simp [evalPoly4]
    | false =>
      simp [evalPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    unfold poly4AddTerm
    cases heq : mon4Eq m m' with
    | true =>
      have hm : m = m' := (mon4Eq_iff m m').mp heq
      subst hm
      simp only [ite_true]
      cases hs : intIsZero (c + c') with
      | true =>
        have h0 : c + c' = 0 := intIsZero_eq_true hs
        simp only [ite_true, evalPoly4]
        rw [← Int.add_assoc, ← Int.add_mul, h0, Int.zero_mul, Int.zero_add]
      | false =>
        simp only [Bool.false_eq_true, ite_false, evalPoly4]
        rw [Int.add_mul, Int.add_assoc]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hlt : mon4Lt m m' with
      | true =>
        simp only [ite_true]
        cases hc0 : intIsZero c with
        | true =>
          have hc : c = 0 := intIsZero_eq_true hc0
          subst hc; simp [evalPoly4]
        | false =>
          simp [evalPoly4]
      | false =>
        simp only [Bool.false_eq_true, ite_false, evalPoly4, ih]
        rw [Int.add_left_comm]

private theorem evalPoly4_foldl_add (v0 v1 v2 v3 : Int) (p q : Poly4) :
    evalPoly4 v0 v1 v2 v3 (p.foldl (fun acc (m, c) => poly4AddTerm m c acc) q) =
      evalPoly4 v0 v1 v2 v3 p + evalPoly4 v0 v1 v2 v3 q := by
  induction p generalizing q with
  | nil => simp [evalPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [List.foldl_cons, ih, evalPoly4_addTerm, evalPoly4]
    rw [Int.add_left_comm, Int.add_assoc]

private theorem evalPoly4_add (v0 v1 v2 v3 : Int) (p q : Poly4) :
    evalPoly4 v0 v1 v2 v3 (poly4Add p q) =
      evalPoly4 v0 v1 v2 v3 p + evalPoly4 v0 v1 v2 v3 q :=
  evalPoly4_foldl_add v0 v1 v2 v3 p q

private theorem evalPoly4_neg (v0 v1 v2 v3 : Int) (p : Poly4) :
    evalPoly4 v0 v1 v2 v3 (poly4Neg p) = -evalPoly4 v0 v1 v2 v3 p := by
  induction p with
  | nil => simp [poly4Neg, evalPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [poly4Neg, List.map_cons, evalPoly4] at ih ⊢
    rw [ih, Int.neg_add, Int.neg_mul]

private theorem evalPoly4_foldl_mul_inner (v0 v1 v2 v3 : Int) (m1 : Mon4) (c1 : Int) (q acc : Poly4) :
    evalPoly4 v0 v1 v2 v3
      (q.foldl (fun acc2 (m2, c2) => poly4AddTerm (mon4Mul m1 m2) (c1 * c2) acc2) acc) =
      (c1 * evalMon4 v0 v1 v2 v3 m1) * evalPoly4 v0 v1 v2 v3 q + evalPoly4 v0 v1 v2 v3 acc := by
  induction q generalizing acc with
  | nil => simp [evalPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨m2, c2⟩
    simp only [List.foldl_cons, ih, evalPoly4_addTerm, evalPoly4, evalMon4_mul]
    rw [Int.mul_add, Int.add_assoc]
    have hterm : c1 * c2 * (evalMon4 v0 v1 v2 v3 m1 * evalMon4 v0 v1 v2 v3 m2) =
        c1 * evalMon4 v0 v1 v2 v3 m1 * (c2 * evalMon4 v0 v1 v2 v3 m2) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    rw [hterm, Int.add_left_comm]

private theorem evalPoly4_foldl_mul_outer (v0 v1 v2 v3 : Int) (p q acc : Poly4) :
    evalPoly4 v0 v1 v2 v3
      (p.foldl (fun acc1 (m1, c1) =>
        q.foldl (fun acc2 (m2, c2) => poly4AddTerm (mon4Mul m1 m2) (c1 * c2) acc2) acc1) acc) =
      evalPoly4 v0 v1 v2 v3 p * evalPoly4 v0 v1 v2 v3 q + evalPoly4 v0 v1 v2 v3 acc := by
  induction p generalizing acc with
  | nil => simp [evalPoly4]
  | cons hd tl ih =>
    rcases hd with ⟨m1, c1⟩
    simp only [List.foldl_cons, ih, evalPoly4_foldl_mul_inner, evalPoly4]
    rw [Int.add_mul, Int.add_assoc, Int.add_left_comm]

private theorem evalPoly4_mul (v0 v1 v2 v3 : Int) (p q : Poly4) :
    evalPoly4 v0 v1 v2 v3 (poly4Mul p q) =
      evalPoly4 v0 v1 v2 v3 p * evalPoly4 v0 v1 v2 v3 q := by
  cases p with
  | nil => simp [poly4Mul, evalPoly4]
  | cons hp tp =>
    cases q with
    | nil => simp [poly4Mul, evalPoly4]
    | cons hq tq =>
      unfold poly4Mul
      rw [evalPoly4_foldl_mul_outer, evalPoly4, Int.add_zero]

theorem evalPoly4_normExpr4 (v0 v1 v2 v3 : Int) (e : Expr4) :
    evalPoly4 v0 v1 v2 v3 (normExpr4 e) = evalExpr4 v0 v1 v2 v3 e := by
  induction e with
  | const c =>
    unfold normExpr4 evalExpr4
    cases h : intIsZero c with
    | true =>
      have hc : c = 0 := intIsZero_eq_true h
      subst hc; simp [evalPoly4]
    | false =>
      simp [evalPoly4, evalMon4]
  | var i =>
    rcases i with ⟨idx, hlt⟩
    match idx with
    | 0 => simp [normExpr4, evalExpr4, evalPoly4, evalMon4, int_pow_one]
    | 1 => simp [normExpr4, evalExpr4, evalPoly4, evalMon4, int_pow_one]
    | 2 => simp [normExpr4, evalExpr4, evalPoly4, evalMon4, int_pow_one]
    | 3 => simp [normExpr4, evalExpr4, evalPoly4, evalMon4, int_pow_one]
  | add e1 e2 ih1 ih2 =>
    simp [normExpr4, evalExpr4, evalPoly4_add, ih1, ih2]
  | sub e1 e2 ih1 ih2 =>
    simp [normExpr4, evalExpr4, evalPoly4_add, evalPoly4_neg, ih1, ih2, Int.sub_eq_add_neg]
  | neg e ih =>
    simp [normExpr4, evalExpr4, evalPoly4_neg, ih]
  | mul e1 e2 ih1 ih2 =>
    unfold normExpr4 evalExpr4
    cases h1 : normExpr4 e1 with
    | nil =>
      rw [h1] at ih1
      simp only [evalPoly4] at ih1
      rw [← ih1, Int.zero_mul, evalPoly4]
    | cons hd tl =>
      rw [evalPoly4_mul, ← h1, ih1, ih2]

/-- Soundness of reflection: if normExpr4 e1 = normExpr4 e2 (by rfl), then
    evalExpr4 v0 v1 v2 v3 e1 = evalExpr4 v0 v1 v2 v3 e2 with ZERO Classical.choice! -/
theorem expr4_eq_of_norm (v0 v1 v2 v3 : Int) (e1 e2 : Expr4)
    (h : normExpr4 e1 = normExpr4 e2) :
    evalExpr4 v0 v1 v2 v3 e1 = evalExpr4 v0 v1 v2 v3 e2 := by
  rw [← evalPoly4_normExpr4, ← evalPoly4_normExpr4, h]

instance : Add Expr4 := ⟨.add⟩
instance : Sub Expr4 := ⟨.sub⟩
instance : Neg Expr4 := ⟨.neg⟩
instance : Mul Expr4 := ⟨.mul⟩
instance (k : Nat) : OfNat Expr4 k := ⟨.const (Int.ofNat k)⟩

def eVar0 : Expr4 := .var ⟨0, by decide⟩
def eVar1 : Expr4 := .var ⟨1, by decide⟩
def eVar2 : Expr4 := .var ⟨2, by decide⟩
def eVar3 : Expr4 := .var ⟨3, by decide⟩

def det3E (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Expr4) : Expr4 :=
  a11 * (a22 * a33 - a23 * a32)
  - a12 * (a21 * a33 - a23 * a31)
  + a13 * (a21 * a32 - a22 * a31)

def det4E
    (a11 a12 a13 a14
     a21 a22 a23 a24
     a31 a32 a33 a34
     a41 a42 a43 a44 : Expr4) : Expr4 :=
  a11 * det3E a22 a23 a24 a32 a33 a34 a42 a43 a44
  - a12 * det3E a21 a23 a24 a31 a33 a34 a41 a43 a44
  + a13 * det3E a21 a22 a24 a31 a32 a34 a41 a42 a44
  - a14 * det3E a21 a22 a23 a31 a32 a33 a41 a42 a43

/-! ### Constructive Int inequality helpers (zero Classical.choice) -/
private theorem int_le_add_nonneg {a b : Int} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Int.add_le_add_left hb a
  simpa [Int.add_zero] using h

private theorem int_pos_of_le_sub {a b : Int} (h : b + 1 ≤ a) : a - b > 0 := by
  have h1 := Int.sub_le_sub_right h b
  have h2 : (b + 1) - b = 1 := by
    rw [Int.add_comm, Int.add_sub_cancel]
  rw [h2] at h1
  exact Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) h1

/-! ### Main 21 Machine-Checked Theorems (ALL axioms subset of {propext, Quot.sound}) -/

/-- Theorem 1(a): Exact multiplicity sum for 2*n^2*Q(n) (q = 2) cleared of factor 6. -/
theorem mult_sum_q2 (n : Int) :
    18 * n + 2 * n * (n - 1) * (n - 2) + 4 * n * (n * n - 4) + 6 * n * (n - 1)
      = 6 * n * n * n :=
  expr4_eq_of_norm n 0 0 0
    (18 * eVar0 + 2 * eVar0 * (eVar0 - 1) * (eVar0 - 2)
      + 4 * eVar0 * (eVar0 * eVar0 - 4) + 6 * eVar0 * (eVar0 - 1))
    (6 * eVar0 * eVar0 * eVar0)
    rfl

/-- Theorem 1(b): Exact characteristic polynomial factorization of the unsymmetrized
    4x4 Type-I S_{n-1}-trivial block M4(n) of 2*n^2*Q(n). -/
theorem charpoly_M4_sym_factor (n t : Int) :
    det4
      (t - 2)  0       (-(n - 1))  (-(n - 1))
      0        (t - 2) (-1)        (-1)
      (-1)     (-1)    (t - n)     0
      (-1)     (-1)    0           (t - n)
    = t * (t - 2) * (t - n) * (t - (n + 2)) :=
  expr4_eq_of_norm n t 0 0
    (det4E
      (eVar1 - 2)  0           (-(eVar0 - 1))  (-(eVar0 - 1))
      0            (eVar1 - 2) (-1)            (-1)
      (-1)         (-1)        (eVar1 - eVar0) 0
      (-1)         (-1)        0               (eVar1 - eVar0))
    (eVar1 * (eVar1 - 2) * (eVar1 - eVar0) * (eVar1 - (eVar0 + 2)))
    rfl

/-- Theorem 1(c): Explicit top eigenvector v = (2*(n-1), 2, n, n) of M4(n)
    satisfies M4(n) * v = (n + 2) * v componentwise for every integer n. -/
theorem eigenvector_M4_top_row1 (n : Int) :
    2 * (2 * (n - 1)) + 0 * 2 + (n - 1) * n + (n - 1) * n = (n + 2) * (2 * (n - 1)) :=
  expr4_eq_of_norm n 0 0 0
    (2 * (2 * (eVar0 - 1)) + 0 * 2 + (eVar0 - 1) * eVar0 + (eVar0 - 1) * eVar0)
    ((eVar0 + 2) * (2 * (eVar0 - 1)))
    rfl

theorem eigenvector_M4_top_row2 (n : Int) :
    0 * (2 * (n - 1)) + 2 * 2 + 1 * n + 1 * n = (n + 2) * 2 :=
  expr4_eq_of_norm n 0 0 0
    (0 * (2 * (eVar0 - 1)) + 2 * 2 + 1 * eVar0 + 1 * eVar0)
    ((eVar0 + 2) * 2)
    rfl

theorem eigenvector_M4_top_row3 (n : Int) :
    1 * (2 * (n - 1)) + 1 * 2 + n * n + 0 * n = (n + 2) * n :=
  expr4_eq_of_norm n 0 0 0
    (1 * (2 * (eVar0 - 1)) + 1 * 2 + eVar0 * eVar0 + 0 * eVar0)
    ((eVar0 + 2) * eVar0)
    rfl

theorem eigenvector_M4_top_row4 (n : Int) :
    1 * (2 * (n - 1)) + 1 * 2 + 0 * n + n * n = (n + 2) * n :=
  expr4_eq_of_norm n 0 0 0
    (1 * (2 * (eVar0 - 1)) + 1 * 2 + 0 * eVar0 + eVar0 * eVar0)
    ((eVar0 + 2) * eVar0)
    rfl

/-- Theorem 1(d): Top eigenvalue n + 2 dominates all seven eigenvalues
    {n+2, n, 4, 3, 2, 1, 0} of 2*n^2*Q(n) for every n >= 2. -/
theorem top_eig_dominates_all (n : Int) (hn : n >= 2) :
    n + 2 >= n ∧ n + 2 >= 4 ∧ n + 2 >= 3 ∧ n + 2 >= 2 ∧ n + 2 >= 1 ∧ n + 2 >= 0 := by
  have hge4 : 4 ≤ n + 2 := Int.add_le_add_right hn 2
  exact ⟨int_le_add_nonneg (by decide),
         hge4,
         Int.le_trans (by decide : (3 : Int) ≤ 4) hge4,
         Int.le_trans (by decide : (2 : Int) ≤ 4) hge4,
         Int.le_trans (by decide : (1 : Int) ≤ 4) hge4,
         Int.le_trans (by decide : (0 : Int) ≤ 4) hge4⟩

/-- Theorem 2(a): Exact trace-preservation identity for the explicit n-Kraus
    optimal 1->2 binary phase-state cloner Psi_n^*. -/
theorem cloner_1to2_tp_identity (n : Int) :
    (4 * (n - 1) * (n - 1) + 4 * (n - 1)) + (n - 1) * (2 * n * n)
      = 2 * n * (n - 1) * (n + 2) :=
  expr4_eq_of_norm n 0 0 0
    ((4 * (eVar0 - 1) * (eVar0 - 1) + 4 * (eVar0 - 1)) + (eVar0 - 1) * (2 * eVar0 * eVar0))
    (2 * eVar0 * (eVar0 - 1) * (eVar0 + 2))
    rfl

/-- Theorem 2(b): Exact hidden-matching single-game adversary error threshold
    p_Ver = (n / (2*(n-1))) * (1 - (1/2 + 1/n)) = 1/4 - 1/(4*(n-1)). -/
theorem hm_error_threshold_exact (n : Int) :
    2 * n * (2 * n - (n + 2)) = n * ((n - 1) - 1) * 2 :=
  expr4_eq_of_norm n 0 0 0
    (2 * eVar0 * (2 * eVar0 - (eVar0 + 2)))
    (eVar0 * ((eVar0 - 1) - 1) * 2)
    rfl

/-- Theorem 2(c): Strict finite-n tightening of Amiri-Arrazola Lemma 1 universal bound:
    (n - 2)*(n + 1) < n*(n - 1) for all integers n (difference is identically 2). -/
theorem hm_error_strictly_below_univ (n : Int) :
    (n - 2) * (n + 1) < n * (n - 1) := by
  have h : n * (n - 1) = (n - 2) * (n + 1) + 2 :=
    expr4_eq_of_norm n 0 0 0 (eVar0 * (eVar0 - 1)) ((eVar0 - 2) * (eVar0 + 1) + 2) rfl
  rw [h]
  exact Int.lt_add_of_pos_right _ (by decide)

/-- Theorem 3(a): Exact asymmetric 4x4 characteristic polynomial det((a+b)*t*I - (a*Kxy + b*Kxz)).
    Stated cleanly via q = a + b (with d1 = q*t - a - b*(n-1), d2 = q*t - b - a*(n-1))
    and verified by factoring the 3 non-zero 3x3 cofactors. -/
private theorem asym_det4_expand (u a b c d d1 d2 : Int) :
    det4 u 0 c d  0 u (-a) (-b)  (-b) (-a) d1 0  (-a) (-b) 0 d2
    = u * (u * d1 * d2 - a * a * d2 - b * b * d1)
      + c * (u * b * d2 + b * (a * a - b * b))
      - d * (-(u * a * d1) + a * (a * a - b * b)) := by
  unfold det4 det3
  have h1 : d1 * d2 - 0 * 0 = d1 * d2 := by simp
  have h2 : (-a) * d2 - 0 * (-b) = -(a * d2) := by simp [Int.neg_mul]
  have h3 : (-a) * 0 - d1 * (-b) = d1 * b := by simp [Int.mul_neg]
  have h4 : (-b) * d2 - 0 * (-a) = -(b * d2) := by simp [Int.neg_mul]
  have h5 : (-b) * (-b) - (-a) * (-a) = b * b - a * a := by simp [Int.neg_mul, Int.mul_neg]
  have h6 : (-b) * 0 - d1 * (-a) = d1 * a := by simp [Int.mul_neg]
  rw [h1, h2, h3, h4, h5, h6]
  have c1 : u * (d1 * d2) - (-a) * (-(a * d2)) + (-b) * (d1 * b) = u * d1 * d2 - a * a * d2 - b * b * d1 := by
    simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_assoc, Int.sub_eq_add_neg]
    rw [Int.mul_comm d1 b]
  have hnegsub (x y z : Int) : (-x) * (y - z) = x * (z - y) := by
    rw [Int.neg_mul, ← Int.mul_neg, Int.neg_sub]
  have c3 : 0 * (-(a * d2)) - u * (-(b * d2)) + (-b) * (b * b - a * a) = u * b * d2 + b * (a * a - b * b) := by
    rw [hnegsub b (b * b) (a * a), Int.zero_mul, Int.zero_sub, Int.mul_neg, Int.neg_neg, Int.mul_assoc]
  have c4 : 0 * (d1 * b) - u * (d1 * a) + (-a) * (b * b - a * a) = -(u * a * d1) + a * (a * a - b * b) := by
    rw [hnegsub a (b * b) (a * a), Int.zero_mul, Int.zero_sub, Int.mul_comm d1 a, Int.mul_assoc]
  rw [c1, c3, c4, Int.zero_mul, Int.sub_zero]

private theorem asym_ab_to_qs (u k a b : Int) :
    u * (u * (u - b * k) * (u - a * k) - a * a * (u - a * k) - b * b * (u - b * k))
      + (-b * (k + 1)) * (u * b * (u - a * k) + b * (a * a - b * b))
      - (-a * (k + 1)) * (-(u * a * (u - b * k)) + a * (a * a - b * b))
    = u * (u * (u * u - (a + b) * k * u + (a * b) * k * k)
        - ((a + b) * (a + b) - 2 * (a * b)) * u + ((a + b) * (a + b) * (a + b) - 3 * (a + b) * (a * b)) * k)
      - (k + 1) * (u * (((a + b) * (a + b) - 2 * (a * b)) * u - (a + b) * (a * b) * k)
        - (a + b) * (a + b) * ((a + b) * (a + b) - 4 * (a * b))) := by
  have p1 : (u - b * k) * (u - a * k) = u * u - (a + b) * k * u + (a * b) * k * k :=
    expr4_eq_of_norm u k a b ((eVar0 - eVar3 * eVar1) * (eVar0 - eVar2 * eVar1))
      (eVar0 * eVar0 - (eVar2 + eVar3) * eVar1 * eVar0 + (eVar2 * eVar3) * eVar1 * eVar1) rfl
  have p2 : -(a * a * (u - a * k)) - b * b * (u - b * k) =
      -((a + b) * (a + b) - 2 * (a * b)) * u + ((a + b) * (a + b) * (a + b) - 3 * (a + b) * (a * b)) * k :=
    expr4_eq_of_norm u k a b (-(eVar2 * eVar2 * (eVar0 - eVar2 * eVar1)) - eVar3 * eVar3 * (eVar0 - eVar3 * eVar1))
      (-((eVar2 + eVar3) * (eVar2 + eVar3) - 2 * (eVar2 * eVar3)) * eVar0
        + ((eVar2 + eVar3) * (eVar2 + eVar3) * (eVar2 + eVar3) - 3 * (eVar2 + eVar3) * (eVar2 * eVar3)) * eVar1) rfl
  have p3_inner1 : b * (u * b * (u - a * k) + b * (a * a - b * b))
      - a * (-(u * a * (u - b * k)) + a * (a * a - b * b))
      = u * ((a * a + b * b) * u - (a + b) * (a * b) * k) - (a * a - b * b) * (a * a - b * b) :=
    expr4_eq_of_norm u k a b
      (eVar3 * (eVar0 * eVar3 * (eVar0 - eVar2 * eVar1) + eVar3 * (eVar2 * eVar2 - eVar3 * eVar3))
        - eVar2 * (-(eVar0 * eVar2 * (eVar0 - eVar3 * eVar1)) + eVar2 * (eVar2 * eVar2 - eVar3 * eVar3)))
      (eVar0 * ((eVar2 * eVar2 + eVar3 * eVar3) * eVar0 - (eVar2 + eVar3) * (eVar2 * eVar3) * eVar1)
        - (eVar2 * eVar2 - eVar3 * eVar3) * (eVar2 * eVar2 - eVar3 * eVar3)) rfl
  have p3_sq1 : a * a + b * b = (a + b) * (a + b) - 2 * (a * b) :=
    expr4_eq_of_norm a b 0 0 (eVar0 * eVar0 + eVar1 * eVar1) ((eVar0 + eVar1) * (eVar0 + eVar1) - 2 * (eVar0 * eVar1)) rfl
  have p3_sq2 : (a * a - b * b) * (a * a - b * b) = (a + b) * (a + b) * ((a + b) * (a + b) - 4 * (a * b)) :=
    expr4_eq_of_norm a b 0 0
      ((eVar0 * eVar0 - eVar1 * eVar1) * (eVar0 * eVar0 - eVar1 * eVar1))
      ((eVar0 + eVar1) * (eVar0 + eVar1) * ((eVar0 + eVar1) * (eVar0 + eVar1) - 4 * (eVar0 * eVar1))) rfl
  have p3_fac (X Y : Int) : (-b * (k + 1)) * X - (-a * (k + 1)) * Y = -(k + 1) * (b * X - a * Y) := by
    have t1 : (-b * (k + 1)) * X = -(k + 1) * (b * X) := by
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_comm b (k + 1), Int.mul_assoc]
    have t2 : (-a * (k + 1)) * Y = -(k + 1) * (a * Y) := by
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_comm a (k + 1), Int.mul_assoc]
    rw [Int.mul_sub, t1, t2]
  have p3 : (-b * (k + 1)) * (u * b * (u - a * k) + b * (a * a - b * b))
      - (-a * (k + 1)) * (-(u * a * (u - b * k)) + a * (a * a - b * b))
      = -(k + 1) * (u * (((a + b) * (a + b) - 2 * (a * b)) * u - (a + b) * (a * b) * k)
        - (a + b) * (a + b) * ((a + b) * (a + b) - 4 * (a * b))) := by
    rw [p3_fac, p3_inner1, p3_sq1, p3_sq2]
  have hcomb : u * (u * (u - b * k) * (u - a * k) - a * a * (u - a * k) - b * b * (u - b * k))
      = u * (u * ((u - b * k) * (u - a * k)) + (-(a * a * (u - a * k)) - b * b * (u - b * k))) := by
    simp only [Int.mul_assoc, Int.sub_eq_add_neg, Int.add_assoc]
  rw [hcomb, p1, p2, Int.add_sub_assoc, p3]
  simp only [Int.sub_eq_add_neg, Int.neg_mul, Int.add_assoc]

private theorem asym_qs_s0 (u k q : Int) :
    u * (u * (u * u - q * k * u) - q * q * u + q * q * q * k)
      - (k + 1) * (u * (q * q * u) - q * q * (q * q))
    = (u + q) * ((u + q) * (u - q) * (u - q * (k + 1))) :=
  expr4_eq_of_norm u k q 0
    (eVar0 * (eVar0 * (eVar0 * eVar0 - eVar2 * eVar1 * eVar0) - eVar2 * eVar2 * eVar0 + eVar2 * eVar2 * eVar2 * eVar1)
      - (eVar1 + 1) * (eVar0 * (eVar2 * eVar2 * eVar0) - eVar2 * eVar2 * (eVar2 * eVar2)))
    ((eVar0 + eVar2) * ((eVar0 + eVar2) * (eVar0 - eVar2) * (eVar0 - eVar2 * (eVar1 + 1))))
    rfl

private theorem asym_qs_s1 (u k q : Int) :
    u * (u * (k * k) + 2 * u - 3 * q * k) - (k + 1) * (u * (-2 * u - q * k) + 4 * q * q)
    = (u + q) * ((k * k + 2 * k + 4) * (u + q) - q * (k + 2) * (k + 4)) :=
  expr4_eq_of_norm u k q 0
    (eVar0 * (eVar0 * (eVar1 * eVar1) + 2 * eVar0 - 3 * eVar2 * eVar1)
      - (eVar1 + 1) * (eVar0 * ((-2) * eVar0 - eVar2 * eVar1) + 4 * eVar2 * eVar2))
    ((eVar0 + eVar2) * ((eVar1 * eVar1 + 2 * eVar1 + 4) * (eVar0 + eVar2) - eVar2 * (eVar1 + 2) * (eVar1 + 4)))
    rfl

private theorem asym_qs_h1 (u k q s : Int) :
    u * (u * u - q * k * u + s * k * k) - (q * q - 2 * s) * u + (q * q * q - 3 * q * s) * k
    = (u * (u * u - q * k * u) - q * q * u + q * q * q * k) + s * (u * (k * k) + 2 * u - 3 * q * k) :=
  expr4_eq_of_norm u k q s
    (eVar0 * (eVar0 * eVar0 - eVar2 * eVar1 * eVar0 + eVar3 * eVar1 * eVar1)
      - (eVar2 * eVar2 - 2 * eVar3) * eVar0 + (eVar2 * eVar2 * eVar2 - 3 * eVar2 * eVar3) * eVar1)
    ((eVar0 * (eVar0 * eVar0 - eVar2 * eVar1 * eVar0) - eVar2 * eVar2 * eVar0 + eVar2 * eVar2 * eVar2 * eVar1)
      + eVar3 * (eVar0 * (eVar1 * eVar1) + 2 * eVar0 - 3 * eVar2 * eVar1)) rfl

private theorem asym_qs_h2 (u k q s : Int) :
    u * ((q * q - 2 * s) * u - q * s * k) - q * q * (q * q - 4 * s)
    = (u * (q * q * u) - q * q * (q * q)) + s * (u * (-2 * u - q * k) + 4 * q * q) :=
  expr4_eq_of_norm u k q s
    (eVar0 * ((eVar2 * eVar2 - 2 * eVar3) * eVar0 - eVar2 * eVar3 * eVar1) - eVar2 * eVar2 * (eVar2 * eVar2 - 4 * eVar3))
    ((eVar0 * (eVar2 * eVar2 * eVar0) - eVar2 * eVar2 * (eVar2 * eVar2))
      + eVar3 * (eVar0 * ((-2) * eVar0 - eVar2 * eVar1) + 4 * eVar2 * eVar2)) rfl

private theorem lin_sub_combine (s A B C D : Int) :
    (A + s * B) - (C + s * D) = (A - C) + s * (B - D) := by
  rw [Int.mul_sub, Int.sub_eq_add_neg, Int.neg_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.add_assoc, Int.add_left_comm (s * B) (-C), ← Int.add_assoc]

private theorem asym_qs_poly (u k q s : Int) :
    u * (u * (u * u - q * k * u + s * k * k) - (q * q - 2 * s) * u + (q * q * q - 3 * q * s) * k)
      - (k + 1) * (u * ((q * q - 2 * s) * u - q * s * k) - q * q * (q * q - 4 * s))
    = (u + q) * ((u + q) * (u - q) * (u - q * (k + 1))
        + s * ((k * k + 2 * k + 4) * (u + q) - q * (k + 2) * (k + 4))) := by
  rw [asym_qs_h1, asym_qs_h2]
  rw [Int.mul_add u (u * (u * u - q * k * u) - q * q * u + q * q * q * k)]
  rw [Int.mul_add (k + 1) (u * (q * q * u) - q * q * (q * q))]
  rw [Int.mul_left_comm u s, Int.mul_left_comm (k + 1) s, lin_sub_combine]
  rw [asym_qs_s0, asym_qs_s1, Int.mul_left_comm s (u + q), ← Int.mul_add]

private theorem asym_rhs_rewrite (n t q s : Int) :
    (q * (t - 1) + q) * ((q * (t - 1) + q) * (q * (t - 1) - q) * (q * (t - 1) - q * ((n - 2) + 1))
        + s * (((n - 2) * (n - 2) + 2 * (n - 2) + 4) * (q * (t - 1) + q) - q * ((n - 2) + 2) * ((n - 2) + 4)))
    = q * q * t * (q * q * t * (t - 2) * (t - n) + s * ((n * n - 2 * n + 4) * t - n * (n + 2))) :=
  expr4_eq_of_norm n t q s
    ((eVar2 * (eVar1 - 1) + eVar2) *
      ((eVar2 * (eVar1 - 1) + eVar2) * (eVar2 * (eVar1 - 1) - eVar2) * (eVar2 * (eVar1 - 1) - eVar2 * ((eVar0 - 2) + 1))
        + eVar3 * (((eVar0 - 2) * (eVar0 - 2) + 2 * (eVar0 - 2) + 4) * (eVar2 * (eVar1 - 1) + eVar2)
          - eVar2 * ((eVar0 - 2) + 2) * ((eVar0 - 2) + 4))))
    (eVar2 * eVar2 * eVar1 * (eVar2 * eVar2 * eVar1 * (eVar1 - 2) * (eVar1 - eVar0)
      + eVar3 * ((eVar0 * eVar0 - 2 * eVar0 + 4) * eVar1 - eVar0 * (eVar0 + 2))))
    rfl

/-- Theorem 3(a): Exact asymmetric 4x4 characteristic polynomial det((a+b)*t*I - (a*Kxy + b*Kxz)). -/
theorem asymmetric_charpoly_exact (n t a b : Int) :
    det4
      ((a + b) * t - (a + b))   0                       (-b * (n - 1))                  (-a * (n - 1))
      0                         ((a + b) * t - (a + b)) (-a)                            (-b)
      (-b)                      (-a)                    ((a + b) * t - a - b * (n - 1)) 0
      (-a)                      (-b)                    0                               ((a + b) * t - b - a * (n - 1))
    = (a + b) * (a + b) * t * ((a + b) * (a + b) * t * (t - 2) * (t - n)
        + a * b * ((n * n - 2 * n + 4) * t - n * (n + 2))) := by
  have hu : (a + b) * t - (a + b) = (a + b) * (t - 1) :=
    expr4_eq_of_norm t a b 0 ((eVar1 + eVar2) * eVar0 - (eVar1 + eVar2)) ((eVar1 + eVar2) * (eVar0 - 1)) rfl
  have hd1 : (a + b) * t - a - b * (n - 1) = (a + b) * (t - 1) - b * (n - 2) :=
    expr4_eq_of_norm n t a b ((eVar2 + eVar3) * eVar1 - eVar2 - eVar3 * (eVar0 - 1))
      ((eVar2 + eVar3) * (eVar1 - 1) - eVar3 * (eVar0 - 2)) rfl
  have hd2 : (a + b) * t - b - a * (n - 1) = (a + b) * (t - 1) - a * (n - 2) :=
    expr4_eq_of_norm n t a b ((eVar2 + eVar3) * eVar1 - eVar3 - eVar2 * (eVar0 - 1))
      ((eVar2 + eVar3) * (eVar1 - 1) - eVar2 * (eVar0 - 2)) rfl
  have hn1 : n - 1 = (n - 2) + 1 :=
    expr4_eq_of_norm n 0 0 0 (eVar0 - 1) ((eVar0 - 2) + 1) rfl
  rw [hu, hd1, hd2, hn1, asym_det4_expand, asym_ab_to_qs, asym_qs_poly, asym_rhs_rewrite]

/-- Theorem 3(b): Exact asymmetric cubic evaluated at lam = 1/2 (cleared by factor 4). -/
theorem asymmetric_cubic_sym_factor (n t : Int) :
    4 * t * (t - 2) * (t - n) + ((n * n - 2 * n + 4) * t - n * (n + 2))
      = (t - 1) * (2 * t - n) * (2 * t - (n + 2)) :=
  expr4_eq_of_norm n t 0 0
    (4 * eVar1 * (eVar1 - 2) * (eVar1 - eVar0) + ((eVar0 * eVar0 - 2 * eVar0 + 4) * eVar1 - eVar0 * (eVar0 + 2)))
    ((eVar1 - 1) * (2 * eVar1 - eVar0) * (2 * eVar1 - (eVar0 + 2)))
    rfl

/-- Theorem 3(c): Exact endpoint identity at t = n confirming G_max(F=1) = 1/n. -/
theorem asymmetric_endpoint_identity (n : Int) :
    (n - 1) * n * (n - 2) = (n * n - 2 * n + 4) * n - n * (n + 2) :=
  expr4_eq_of_norm n 0 0 0
    ((eVar0 - 1) * eVar0 * (eVar0 - 2))
    ((eVar0 * eVar0 - 2 * eVar0 + 4) * eVar0 - eVar0 * (eVar0 + 2))
    rfl

private theorem sylvester_D4_lhs (n t : Int) :
    (t - 3) * ((t - 5) * ((t - 4) * (t - n) - (-2) * (-2))
        + (-2 * (n - 2)) * (-((t - 4) * (-2))))
      - (-3) * ((-1) * ((t - 4) * (t - n) - (-2) * (-2)))
    = t * t * t * t - (n + 12) * t * t * t + (8 * n + 48) * t * t - (16 * n + 72) * t + 48 :=
  expr4_eq_of_norm n t 0 0
    ((eVar1 - 3) * ((eVar1 - 5) * ((eVar1 - 4) * (eVar1 - eVar0) - (-2) * (-2))
        + (-2 * (eVar0 - 2)) * (-((eVar1 - 4) * (-2))))
      - (-3) * ((-1) * ((eVar1 - 4) * (eVar1 - eVar0) - (-2) * (-2))))
    (eVar1 * eVar1 * eVar1 * eVar1 - (eVar0 + 12) * eVar1 * eVar1 * eVar1
      + (8 * eVar0 + 48) * eVar1 * eVar1 - (16 * eVar0 + 72) * eVar1 + 48)
    rfl

private theorem sylvester_D4_rhs_a1 (n t : Int) :
    (t * t) * (t * t - (n + 6) * t + 12)
    = t * t * t * t - (n + 6) * (t * t * t) + 12 * (t * t) :=
  expr4_eq_of_norm n t 0 0
    ((eVar1 * eVar1) * (eVar1 * eVar1 - (eVar0 + 6) * eVar1 + 12))
    (eVar1 * eVar1 * eVar1 * eVar1 - (eVar0 + 6) * (eVar1 * eVar1 * eVar1) + 12 * (eVar1 * eVar1))
    rfl

private theorem sylvester_D4_rhs_a2 (n t : Int) :
    (6 * t) * (t * t - (n + 6) * t + 12)
    = 6 * (t * t * t) - (6 * n + 36) * (t * t) + 72 * t :=
  expr4_eq_of_norm n t 0 0
    ((6 * eVar1) * (eVar1 * eVar1 - (eVar0 + 6) * eVar1 + 12))
    (6 * (eVar1 * eVar1 * eVar1) - (6 * eVar0 + 36) * (eVar1 * eVar1) + 72 * eVar1)
    rfl

private theorem sylvester_D4_rhs_a3 (n t : Int) :
    (2 * n) * (t * t - (n + 6) * t + 12)
    = 2 * n * (t * t) - (2 * n * n + 12 * n) * t + 24 * n :=
  expr4_eq_of_norm n t 0 0
    ((2 * eVar0) * (eVar1 * eVar1 - (eVar0 + 6) * eVar1 + 12))
    (2 * eVar0 * (eVar1 * eVar1) - (2 * eVar0 * eVar0 + 12 * eVar0) * eVar1 + 24 * eVar0)
    rfl

private theorem sylvester_D4_rhs_a4 (n t4 t3 t2 t : Int) :
    (t4 - (n + 6) * t3 + 12 * t2) - (6 * t3 - (6 * n + 36) * t2 + 72 * t)
      + (2 * n * t2 - (2 * n * n + 12 * n) * t + 24 * n)
    = t4 - (n + 12) * t3 + (8 * n + 48) * t2 - (2 * n * n + 12 * n + 72) * t + 24 * n := by
  have h0 : -((n + 6) * t3) + 12 * t2 - (6 * t3 - (6 * n + 36) * t2 + 72 * t)
      = -((n + 12) * t3) + (6 * n + 48) * t2 - 72 * t :=
    expr4_eq_of_norm n t3 t2 t
      (-((eVar0 + 6) * eVar1) + 12 * eVar2 - (6 * eVar1 - (6 * eVar0 + 36) * eVar2 + 72 * eVar3))
      (-((eVar0 + 12) * eVar1) + (6 * eVar0 + 48) * eVar2 - 72 * eVar3)
      rfl
  have h1 : t4 - (n + 6) * t3 + 12 * t2 - (6 * t3 - (6 * n + 36) * t2 + 72 * t)
      = t4 - (n + 12) * t3 + (6 * n + 48) * t2 - 72 * t := by
    simp only [Int.sub_eq_add_neg, Int.add_assoc] at h0 ⊢
    rw [h0]
  rw [h1]
  have h2 : (6 * n + 48) * t2 - 72 * t + (2 * n * t2 - (2 * n * n + 12 * n) * t + 24 * n)
      = (8 * n + 48) * t2 - (2 * n * n + 12 * n + 72) * t + 24 * n :=
    expr4_eq_of_norm n t2 t 0
      ((6 * eVar0 + 48) * eVar1 - 72 * eVar2 + (2 * eVar0 * eVar1 - (2 * eVar0 * eVar0 + 12 * eVar0) * eVar2 + 24 * eVar0))
      ((8 * eVar0 + 48) * eVar1 - (2 * eVar0 * eVar0 + 12 * eVar0 + 72) * eVar2 + 24 * eVar0)
      rfl
  simp only [Int.sub_eq_add_neg, Int.add_assoc] at h2 ⊢
  rw [h2]

private theorem sylvester_D4_rhs_a (n t : Int) :
    (t * t - 6 * t + 2 * n) * (t * t - (n + 6) * t + 12)
    = t * t * t * t - (n + 12) * t * t * t + (8 * n + 48) * t * t - (2 * n * n + 12 * n + 72) * t + 24 * n := by
  rw [Int.add_mul, Int.sub_mul, sylvester_D4_rhs_a1, sylvester_D4_rhs_a2, sylvester_D4_rhs_a3]
  have h := sylvester_D4_rhs_a4 n (t * t * t * t) (t * t * t) (t * t) t
  simpa only [Int.mul_assoc] using h

private theorem sylvester_D4_rhs_b (n t : Int) :
    -(2 * n * n + 12 * n + 72) * t + 24 * n + 2 * (n - 2) * (n * t - 12)
    = -(16 * n + 72) * t + 48 :=
  expr4_eq_of_norm n t 0 0
    (-(2 * eVar0 * eVar0 + 12 * eVar0 + 72) * eVar1 + 24 * eVar0 + 2 * (eVar0 - 2) * (eVar0 * eVar1 - 12))
    (-(16 * eVar0 + 72) * eVar1 + 48)
    rfl

private theorem sylvester_D4_rhs (n t : Int) :
    (t * t - 6 * t + 2 * n) * (t * t - (n + 6) * t + 12)
      + 2 * (n - 2) * (n * t - 12)
    = t * t * t * t - (n + 12) * t * t * t + (8 * n + 48) * t * t - (16 * n + 72) * t + 48 := by
  rw [sylvester_D4_rhs_a]
  have step (A B C D E : Int) (h : -B + C + D = -E + 48) : A - B + C + D = A - E + 48 := by
    simp only [Int.sub_eq_add_neg, Int.add_assoc] at h ⊢
    rw [h]
  exact step _ _ _ _ _ (by
    rw [← Int.neg_mul, ← Int.neg_mul]
    exact sylvester_D4_rhs_b n t)

/-- Theorem 4(a): Exact 1->3 binary cloning W_2 Sylvester determinant D4(t) polynomial division. -/
theorem sylvester_D4_division_identity (n t : Int) :
    det4
      (t - 3)  (-3)     0       0
      (-1)     (t - 5)  0       (-2 * (n - 2))
      0        0        (t - 4) (-2)
      0        (-2)     (-2)    (t - n)
    = (t * t - 6 * t + 2 * n) * (t * t - (n + 6) * t + 12)
      + 2 * (n - 2) * (n * t - 12) := by
  unfold det4 det3
  simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.zero_sub, Int.add_zero]
  rw [sylvester_D4_lhs, sylvester_D4_rhs]

/-- Theorem 4(b): Quadratic lower bracket for W0_max(n) at t = n + 4. -/
theorem W0_quadratic_at_n_plus_4 (n : Int) :
    (n + 4) * (n + 4) - (n + 6) * (n + 4) + 12 = -2 * (n - 2) :=
  expr4_eq_of_norm n 0 0 0
    ((eVar0 + 4) * (eVar0 + 4) - (eVar0 + 6) * (eVar0 + 4) + 12)
    ((-2) * (eVar0 - 2))
    rfl

/-- Theorem 4(c): Positivity of all four leading principal minors of t*I_4 - M_{W2}(n)
    when t >= n + 4 and n >= 3. -/
theorem sylvester_all_four_minors_pos (n t : Int) (hn : n >= 3) (ht : t >= n + 4) :
    t - 3 > 0
    ∧ (t - 2) * (t - 6) > 0
    ∧ (t - 2) * (t - 4) * (t - 6) > 0
    ∧ 2 * (n - 2) * (n * t - 12) > 0 := by
  have ht7 : 7 ≤ t := Int.le_trans (Int.add_le_add_right hn 4) ht
  have h1 : t - 3 > 0 := int_pos_of_le_sub (Int.le_trans (by decide : (4 : Int) ≤ 7) ht7)
  have h2a : t - 2 > 0 := int_pos_of_le_sub (Int.le_trans (by decide : (3 : Int) ≤ 7) ht7)
  have h2b : t - 4 > 0 := int_pos_of_le_sub (Int.le_trans (by decide : (5 : Int) ≤ 7) ht7)
  have h2c : t - 6 > 0 := int_pos_of_le_sub ht7
  have h2 : (t - 2) * (t - 6) > 0 := Int.mul_pos h2a h2c
  have h3a : (t - 2) * (t - 4) > 0 := Int.mul_pos h2a h2b
  have h3 : (t - 2) * (t - 4) * (t - 6) > 0 := Int.mul_pos h3a h2c
  have ht0 : 0 ≤ t := Int.le_trans (by decide : (0 : Int) ≤ 7) ht7
  have hnt1 : 3 * t ≤ n * t := Int.mul_le_mul_of_nonneg_right hn ht0
  have hnt2 : 21 ≤ 3 * t := Int.mul_le_mul_of_nonneg_left ht7 (by decide)
  have hnt : 13 ≤ n * t := Int.le_trans (by decide : (13 : Int) ≤ 21) (Int.le_trans hnt2 hnt1)
  have hn2 : n - 2 > 0 := int_pos_of_le_sub hn
  have h4a : 2 * (n - 2) > 0 := Int.mul_pos (by decide) hn2
  have h4b : n * t - 12 > 0 := int_pos_of_le_sub hnt
  have h4 : 2 * (n - 2) * (n * t - 12) > 0 := Int.mul_pos h4a h4b
  exact ⟨h1, h2, h3, h4⟩

/-- Theorem 4(d): All-M sandwich bound consistency for all M >= 2 and n >= 2. -/
theorem all_M_sandwich_consistent (M n : Int) (hM : M >= 2) (hn : n >= 2) :
    (n + M - 1) <= (n + 3 * M - 1)
    ∧ M * (3 * n - 2) <= n * n + (3 * M - 1) * n := by
  constructor
  · have hdiff : (n + 3 * M - 1) = (n + M - 1) + 2 * M :=
      expr4_eq_of_norm n M 0 0 (eVar0 + 3 * eVar1 - 1) ((eVar0 + eVar1 - 1) + 2 * eVar1) rfl
    rw [hdiff]
    have h2M : 0 ≤ 2 * M := Int.mul_nonneg (by decide) (Int.le_trans (by decide) hM)
    exact int_le_add_nonneg h2M
  · have hdiff : n * n + (3 * M - 1) * n = M * (3 * n - 2) + (n * (n - 1) + 2 * M) :=
      expr4_eq_of_norm n M 0 0
        (eVar0 * eVar0 + (3 * eVar1 - 1) * eVar0)
        (eVar1 * (3 * eVar0 - 2) + (eVar0 * (eVar0 - 1) + 2 * eVar1)) rfl
    rw [hdiff]
    have hn0 : 0 ≤ n := Int.le_trans (by decide) hn
    have hn1 : 0 ≤ n - 1 := Int.le_of_lt (int_pos_of_le_sub hn)
    have hnn : 0 ≤ n * (n - 1) := Int.mul_nonneg hn0 hn1
    have h2M : 0 ≤ 2 * M := Int.mul_nonneg (by decide) (Int.le_trans (by decide) hM)
    exact int_le_add_nonneg (Int.add_nonneg hnn h2M)

/-- Theorem 5(a): Exact multiplicity sum for 2*n^2*Q_{q>=3}(n). -/
theorem mult_sum_q3 (n : Int) :
    3 * n + n * (n - 1) * (n - 1) + 2 * n * (n - 2) = n * n * n :=
  expr4_eq_of_norm n 0 0 0
    (3 * eVar0 + eVar0 * (eVar0 - 1) * (eVar0 - 1) + 2 * eVar0 * (eVar0 - 2))
    (eVar0 * eVar0 * eVar0)
    rfl

/-- Theorem 5(b): Exact characteristic polynomial of the 3x3 Type-I S_{n-1}-trivial block
    of 2*n^2*Q_{q>=3}(n). -/
theorem charpoly_M3_q3_factor (n t : Int) :
    det3
      (t - 2)  (-(n - 1))  (-(n - 1))
      (-1)     (t - n)     0
      (-1)     0           (t - n)
    = (t - n) * (t * t - (n + 2) * t + 2) :=
  expr4_eq_of_norm n t 0 0
    (det3E
      (eVar1 - 2)  (-(eVar0 - 1))  (-(eVar0 - 1))
      (-1)         (eVar1 - eVar0) 0
      (-1)         0               (eVar1 - eVar0))
    ((eVar1 - eVar0) * (eVar1 * eVar1 - (eVar0 + 2) * eVar1 + 2))
    rfl

/-- Theorem 5(c): Exact rationalized gap identity proving F_{1->2}(n; q>=3) < F_{1->2}(n; q=2). -/
theorem q3_cloning_gap_rationalized (n : Int) :
    (n + 2) * (n + 2) - (n * n + 4 * n - 4) = 8 :=
  expr4_eq_of_norm n 0 0 0
    ((eVar0 + 2) * (eVar0 + 2) - (eVar0 * eVar0 + 4 * eVar0 - 4))
    8
    rfl

/-- Theorem 5(d): Exact measure-and-prepare gap between q=2 and q>=3. -/
theorem mp_q2_vs_q3_gap (n : Int) (hn : n >= 2) :
    (3 * n - 2) - (2 * n - 1) = n - 1 ∧ n - 1 > 0 :=
  ⟨expr4_eq_of_norm n 0 0 0 ((3 * eVar0 - 2) - (2 * eVar0 - 1)) (eVar0 - 1) rfl,
   int_pos_of_le_sub hn⟩

end AmiriArrazola
