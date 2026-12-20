import Init

/-!
A concrete lower bound for quaternary unit-cost edit codes.
Check with Lean 4.37.0. No external files or native evaluation are required.
-/
namespace Code375b

inductive Letter where
  | A | C | G | T
  deriving DecidableEq

open Letter
abbrev Word := List Letter

/-- At most one unit edit. A common prefix can be kept for free. -/
inductive Near : Word → Word → Prop where
  | same (x : Word) : Near x x
  | del (a : Letter) (x : Word) : Near (a :: x) x
  | ins (a : Letter) (x : Word) : Near x (a :: x)
  | sub (a b : Letter) (x : Word) : Near (a :: x) (b :: x)
  | keep (a : Letter) {x y : Word} : Near x y → Near (a :: x) (a :: y)

/-- Every ordinary edit script of length n is such a path.
    Idle steps are also allowed, so this is a budget of at most n. -/
inductive Edits : Nat → Word → Word → Prop where
  | nil (x : Word) : Edits 0 x x
  | step {n x y z} : Near x y → Edits n y z → Edits (n + 1) x z

theorem Near.symm {x y} (h : Near x y) : Near y x := by
  induction h with
  | same => exact .same _
  | del => exact .ins _ _
  | ins => exact .del _ _
  | sub => exact .sub _ _ _
  | keep a _ ih => exact .keep a ih

/-- Distinct list positions must have disjoint closed radius-one balls. -/
def Apart (x y : Word) := ∀ z, Near x z → Near y z → False

theorem Apart.min_dist {x y} (h : Apart x y) {n} (p : Edits n x y) : 3 ≤ n := by
  cases p with
  | nil => exact False.elim (h _ (.same _) (.same _))
  | step e p =>
    cases p with
    | nil => exact False.elim (h _ e (.same _))
    | step f p =>
      cases p with
      | nil => exact False.elim (h _ e f.symm)
      | step => omega

def digit : Letter → Nat
  | A => 0
  | C => 1
  | G => 2
  | T => 3

/-- A leading sentinel in base four separates lengths. Only the fact that
    equal outputs mark the same bit is needed. A collision would be safe. -/
def index : Word → Nat
  | [] => 1
  | a :: xs => 4 * index xs + digit a

def mark (i : Nat) : Nat := 1 <<< i

def four (f : Letter → Nat) : Nat :=
  mark (f A) ||| mark (f C) ||| mark (f G) ||| mark (f T)

/-- Union of marked positions for all one-edit outputs. The continuation f
    reattaches the prefix which has already been processed. -/
def sphere : Word → (Word → Nat) → Nat
  | [], f => mark (f []) ||| four (fun a => f [a])
  | a :: xs, f =>
    mark (f xs) ||| four (fun b => f (b :: a :: xs)) |||
    four (fun b => f (b :: xs)) ||| sphere xs (fun ys => f (a :: ys))

def ball (x : Word) := sphere x index

def union : List Word → Nat
  | [] => 0
  | x :: xs => ball x ||| union xs

def check : List Word → Bool
  | [] => true
  | x :: xs => (x.length == 7) && ((ball x &&& union xs) == 0) && check xs

theorem marked (i : Nat) : (mark i).testBit i = true := by
  simp [mark, Nat.testBit_shiftLeft]

theorem four_hits (f : Letter → Nat) (a : Letter) :
    (four f).testBit (f a) = true := by
  cases a <;> simp [four, marked]

theorem same_hit (x : Word) (f : Word → Nat) :
    (sphere x f).testBit (f x) = true := by
  induction x generalizing f with
  | nil => simp [sphere, marked]
  | cons a xs ih =>
    have h := ih (fun ys => f (a :: ys))
    simp only [sphere, Nat.testBit_or, Bool.or_eq_true]
    exact .inr h

theorem near_hit {x y : Word} (h : Near x y) (f : Word → Nat) :
    (sphere x f).testBit (f y) = true := by
  induction h generalizing f with
  | same => exact same_hit _ _
  | del => simp [sphere, marked]
  | ins b xs =>
    cases xs with
    | nil =>
      simp only [sphere, Nat.testBit_or, Bool.or_eq_true]
      exact .inr (four_hits (fun a => f [a]) b)
    | cons a t =>
      simp only [sphere, Nat.testBit_or, Bool.or_eq_true]
      exact .inl (.inl (.inr (four_hits (fun c => f (c :: a :: t)) b)))
  | sub a b xs =>
    simp only [sphere, Nat.testBit_or, Bool.or_eq_true]
    exact .inl (.inr (four_hits (fun c => f (c :: xs)) b))
  | keep a _ ih =>
    simp only [sphere, Nat.testBit_or, Bool.or_eq_true]
    exact .inr (ih (fun ys => f (a :: ys)))

theorem union_hit {x y : Word} {xs : List Word} (mem : x ∈ xs) (h : Near x y) :
    (union xs).testBit (index y) = true := by
  induction xs with
  | nil => simp at mem
  | cons z zs ih =>
    simp only [union, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp mem with rfl | m
    · exact .inl (near_hit h index)
    · exact .inr (ih m)

theorem sound {xs : List Word} (h : check xs = true) :
    (∀ x ∈ xs, x.length = 7) ∧ xs.Pairwise Apart := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨len, pw⟩ := ih h.2
    refine ⟨List.forall_mem_cons.mpr ⟨h.1.1, len⟩, List.pairwise_cons.mpr ⟨?_, pw⟩⟩
    intro b mem z h₁ h₂
    have left : (ball a).testBit (index z) = true := near_hit h₁ index
    have right := union_hit mem h₂
    have both := congrArg (fun m => Nat.testBit m (index z)) h.1.2
    simp [left, right] at both

theorem separate {xs : List Word} (h : xs.Pairwise Apart) :
    xs.Nodup ∧ ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ n, Edits n x y → 3 ≤ n := by
  constructor
  · apply List.Pairwise.imp _ h
    intro x y hxy e
    subst y
    exact hxy x (.same _) (.same _)
  · let R : Word → Word → Prop := fun x y => x ≠ y → Apart x y
    have h₁ : xs.Pairwise R := h.imp (S := R) (fun a _ => a)
    have h₂ : xs.Pairwise (flip R) := h.imp (S := flip R) (fun a _ z hy hx => a z hx hy)
    have rel := List.Pairwise.forall_of_forall_of_flip (R := R) (fun _ _ ne => False.elim (ne rfl)) h₁ h₂
    intro x hx y hy d n ed
    exact (rel hx hy d).min_dist ed

/-- A mark at a given position has a unique preimage, also across lengths. -/
theorem digit_bound (a : Letter) : digit a < 4 := by cases a <;> decide

theorem index_range (x : Word) :
    4 ^ x.length ≤ index x ∧ index x < 2 * 4 ^ x.length := by
  induction x with
  | nil => decide
  | cons a xs ih =>
    have h := digit_bound a
    simp only [List.length_cons, Nat.pow_succ, index]
    omega

theorem index_inj (x y : Word) (h : index x = index y) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b ys =>
      have hp : 0 < 4 ^ ys.length := Nat.pow_pos (by decide)
      have hr := index_range ys
      simp only [index] at h
      omega
  | cons a xs ih =>
    cases y with
    | nil =>
      have hp : 0 < 4 ^ xs.length := Nat.pow_pos (by decide)
      have hr := index_range xs
      simp only [index] at h
      omega
    | cons b ys =>
      have ha := digit_bound a
      have hb := digit_bound b
      simp only [index] at h
      have ht : index xs = index ys := by omega
      have hl : digit a = digit b := by omega
      have he : a = b := by cases a <;> cases b <;> simp [digit] at hl ⊢
      rw [he, ih ys ht]

/-- Every branch substitutes one letter, possibly by itself. -/
def replaceOne : Word → (Word → Nat) → Nat
  | [], _ => 0
  | a :: xs, f =>
    f (A :: xs) ||| f (C :: xs) ||| f (G :: xs) ||| f (T :: xs) |||
      replaceOne xs (fun ys => f (a :: ys))

theorem replace_spec (x : Word) (f : Word → Nat) (i : Nat)
    (h : (replaceOne x f).testBit i = true) :
    ∃ y, Near x y ∧ (f y).testBit i = true := by
  induction x generalizing f with
  | nil => simp [replaceOne] at h
  | cons a xs ih =>
    simp only [replaceOne, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · exact ⟨_, .sub a A _, h⟩
    · exact ⟨_, .sub a C _, h⟩
    · exact ⟨_, .sub a G _, h⟩
    · exact ⟨_, .sub a T _, h⟩
    · obtain ⟨y, p, q⟩ := ih (fun ys => f (a :: ys)) h
      exact ⟨a :: y, .keep a p, q⟩

def coverage : List Word → Nat
  | [] => 0
  | x :: xs =>
    replaceOne x (fun y => replaceOne y (fun z => mark (index z))) ||| coverage xs

theorem coverage_spec (xs : List Word) (w : Word)
    (h : (coverage xs).testBit (index w) = true) :
    ∃ x ∈ xs, Edits 2 x w := by
  induction xs with
  | nil => simp [coverage] at h
  | cons x xs ih =>
    simp only [coverage, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with a | b
    · obtain ⟨y, p, t⟩ := replace_spec x _ _ a
      obtain ⟨z, q, e⟩ := replace_spec y _ _ t
      simp only [mark, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
        decide_eq_true_eq] at e
      have hz := index_inj z w e
      subst z
      exact ⟨x, List.mem_cons_self, .step p (.step q (.nil w))⟩
    · obtain ⟨v, hv, d⟩ := ih b
      exact ⟨v, List.mem_cons_of_mem _ hv, d⟩

def intervalMask (n : Nat) : Nat := (((1 <<< n) - 1) <<< n)

theorem interval_bit (n i : Nat) (r : n ≤ i ∧ i < 2*n) :
    (intervalMask n).testBit i = true := by
  have p : (1 : Nat) <<< n = 2 ^ n := by simp [Nat.shiftLeft_eq]
  rw [intervalMask, p, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem covered (xs : List Word) (h : coverage xs = intervalMask 16384)
    (w : Word) (hw : w.length = 7) : ∃ x ∈ xs, Edits 2 x w := by
  apply coverage_spec
  rw [h]
  apply interval_bit
  have r := index_range w
  rw [hw] at r
  exact r

set_option maxRecDepth 8192

def words : List Word := [
  [A,A,A,C,A,C,C], [A,A,A,C,G,A,T], [A,A,A,G,A,G,G],
  [A,A,A,G,T,A,C], [A,A,A,T,A,T,T], [A,A,A,T,C,A,G],
  [A,A,C,A,G,C,G], [A,A,C,C,A,T,A], [A,A,C,C,C,G,T],
  [A,A,C,G,T,T,T], [A,A,C,T,G,A,C], [A,A,G,A,T,G,T],
  [A,A,G,C,G,C,A], [A,A,G,C,T,A,G], [A,A,G,G,G,T,C],
  [A,A,G,T,C,C,C], [A,A,T,A,C,T,C], [A,A,T,C,G,G,G],
  [A,A,T,G,C,A,T], [A,A,T,G,T,G,A], [A,A,T,T,T,C,G],
  [A,C,A,A,G,G,C], [A,C,A,C,G,T,G], [A,C,A,G,C,T,C],
  [A,C,A,G,G,A,A], [A,C,A,T,A,C,A], [A,C,C,A,C,C,A],
  [A,C,C,A,G,T,T], [A,C,C,A,T,G,G], [A,C,C,C,A,A,T],
  [A,C,C,C,T,T,C], [A,C,C,G,A,G,C], [A,C,G,A,A,A,A],
  [A,C,G,C,A,C,G], [A,C,G,G,C,G,T], [A,C,G,G,T,C,A],
  [A,C,G,T,G,G,G], [A,C,G,T,T,A,C], [A,C,T,A,T,A,T],
  [A,C,T,C,C,G,C], [A,C,T,G,A,T,G], [A,C,T,T,C,T,T],
  [A,G,A,A,T,T,G], [A,G,A,C,A,G,A], [A,G,A,G,T,C,T],
  [A,G,A,T,G,C,G], [A,G,A,T,T,A,A], [A,G,C,A,C,A,C],
  [A,G,C,C,G,C,C], [A,G,C,G,G,T,G], [A,G,C,T,A,C,T],
  [A,G,G,A,C,T,T], [A,G,G,A,G,G,A], [A,G,G,A,T,C,C],
  [A,G,G,G,A,A,C], [A,G,G,G,C,C,G], [A,G,G,T,A,T,G],
  [A,G,T,C,C,A,G], [A,G,T,C,T,T,T], [A,G,T,G,A,G,T],
  [A,G,T,T,C,G,A], [A,G,T,T,G,T,C], [A,T,A,A,A,A,C],
  [A,T,A,A,C,C,T], [A,T,A,C,T,G,T], [A,T,A,G,A,T,A],
  [A,T,A,T,C,G,C], [A,T,C,C,T,C,G], [A,T,C,G,C,C,C],
  [A,T,C,G,G,A,T], [A,T,C,T,A,T,C], [A,T,C,T,C,A,A],
  [A,T,G,A,G,A,G], [A,T,G,C,A,G,C], [A,T,G,C,C,T,A],
  [A,T,G,G,T,G,G], [A,T,G,T,T,C,T], [A,T,T,A,C,G,G],
  [A,T,T,A,G,C,C], [A,T,T,A,T,T,A], [A,T,T,C,A,C,T],
  [A,T,T,T,A,A,G], [A,T,T,T,G,G,T], [C,A,A,A,T,C,C],
  [C,A,A,C,A,G,T], [C,A,A,C,C,T,C], [C,A,A,G,G,G,A],
  [C,A,A,G,T,T,G], [C,A,C,A,C,G,A], [C,A,C,C,C,C,G],
  [C,A,C,C,T,A,T], [C,A,C,G,G,A,G], [C,A,C,T,A,C,C],
  [C,A,C,T,T,G,G], [C,A,G,A,C,T,G], [C,A,G,C,G,A,C],
  [C,A,G,G,C,C,T], [C,A,G,G,T,G,C], [C,A,G,T,C,A,A],
  [C,A,G,T,G,T,T], [C,A,T,A,A,C,G], [C,A,T,A,T,T,T],
  [C,A,T,G,A,A,A], [C,A,T,T,C,G,T], [C,A,T,T,G,C,A],
  [C,C,A,A,G,C,G], [C,C,A,C,A,A,A], [C,C,A,C,C,C,T],
  [C,C,A,C,T,G,C], [C,C,A,G,A,C,C], [C,C,A,T,A,T,G],
  [C,C,A,T,C,A,C], [C,C,C,A,C,A,G], [C,C,C,C,G,G,G],
  [C,C,C,G,C,T,A], [C,C,C,G,T,C,G], [C,C,C,T,G,A,A],
  [C,C,C,T,T,T,T], [C,C,G,A,A,G,T], [C,C,G,A,T,T,A],
  [C,C,G,C,A,T,C], [C,C,G,C,C,G,A], [C,C,G,G,G,T,G],
  [C,C,G,G,T,A,T], [C,C,G,T,G,C,C], [C,C,T,A,A,A,C],
  [C,C,T,A,G,G,A], [C,C,T,C,G,T,T], [C,C,T,C,T,A,G],
  [C,C,T,G,C,G,G], [C,C,T,T,A,C,T], [C,G,A,A,A,G,C],
  [C,G,A,C,C,G,G], [C,G,A,C,G,T,A], [C,G,A,G,A,T,T],
  [C,G,A,G,C,C,A], [C,G,A,T,G,G,T], [C,G,A,T,T,T,C],
  [C,G,C,A,G,C,T], [C,G,C,C,C,T,T], [C,G,C,C,T,C,A],
  [C,G,C,G,T,G,T], [C,G,C,T,A,T,A], [C,G,C,T,C,G,C],
  [C,G,G,A,A,C,A], [C,G,G,C,A,A,T], [C,G,G,C,G,C,G],
  [C,G,G,G,A,G,G], [C,G,G,G,C,T,C], [C,G,G,T,T,A,G],
  [C,G,T,A,C,A,T], [C,G,T,A,G,T,G], [C,G,T,C,A,C,C],
  [C,G,T,G,G,A,C], [C,G,T,T,C,C,G], [C,T,A,A,G,A,T],
  [C,T,A,A,T,G,G], [C,T,A,C,G,C,C], [C,T,A,G,A,A,G],
  [C,T,A,G,C,G,T], [C,T,A,T,C,T,A], [C,T,C,A,A,T,T],
  [C,T,C,A,T,A,A], [C,T,C,C,A,A,C], [C,T,C,G,A,C,A],
  [C,T,C,G,G,G,C], [C,T,C,T,C,C,T], [C,T,C,T,G,T,G],
  [C,T,G,A,G,T,C], [C,T,G,C,C,A,G], [C,T,G,C,T,T,T],
  [C,T,G,G,G,A,A], [C,T,G,T,A,C,G], [C,T,G,T,T,G,A],
  [C,T,T,C,A,T,G], [C,T,T,C,C,C,A], [C,T,T,G,G,C,T],
  [C,T,T,G,T,T,C], [C,T,T,T,A,G,C], [C,T,T,T,T,A,T],
  [G,A,A,A,C,G,G], [G,A,A,G,A,T,C], [G,A,A,G,G,C,G],
  [G,A,A,T,C,C,T], [G,A,A,T,T,T,A], [G,A,C,A,A,G,T],
  [G,A,C,A,C,C,C], [G,A,C,C,G,T,C], [G,A,C,C,T,G,A],
  [G,A,C,T,A,A,A], [G,A,G,A,G,T,A], [G,A,G,C,A,G,G],
  [G,A,G,C,C,T,T], [G,A,G,G,C,A,C], [G,A,G,G,G,G,T],
  [G,A,G,T,T,A,T], [G,A,T,A,G,C,T], [G,A,T,C,G,A,A],
  [G,A,T,C,T,C,C], [G,A,T,G,T,A,G], [G,A,T,T,C,T,G],
  [G,A,T,T,G,G,C], [G,C,A,A,C,T,T], [G,C,A,A,T,A,C],
  [G,C,A,C,G,C,A], [G,C,A,G,T,G,G], [G,C,A,T,A,A,T],
  [G,C,A,T,G,T,C], [G,C,C,C,A,T,G], [G,C,C,C,C,A,C],
  [G,C,C,G,A,C,T], [G,C,C,G,G,G,A], [G,C,C,T,C,C,G],
  [G,C,C,T,T,G,C], [G,C,G,A,A,C,C], [G,C,G,C,G,G,C],
  [G,C,G,C,T,C,T], [G,C,G,G,A,A,G], [G,C,G,T,A,G,A],
  [G,C,G,T,T,T,G], [G,C,T,A,T,C,G], [G,C,T,C,A,G,T],
  [G,C,T,C,C,T,A], [G,C,T,G,C,C,C], [G,C,T,G,G,A,T],
  [G,C,T,T,T,A,A], [G,G,A,A,T,G,T], [G,G,A,C,A,C,T],
  [G,G,A,C,G,A,G], [G,G,A,G,A,A,A], [G,G,A,G,C,T,G],
  [G,G,A,G,G,G,C], [G,G,A,T,A,G,G], [G,G,C,A,A,A,G],
  [G,G,C,A,T,T,A], [G,G,C,C,A,G,C], [G,G,C,G,C,A,T],
  [G,G,C,G,T,C,C], [G,G,C,T,G,T,T], [G,G,G,A,G,A,T],
  [G,G,G,C,C,C,C], [G,G,G,C,T,A,A], [G,G,G,G,T,T,T],
  [G,G,G,T,C,G,T], [G,G,G,T,G,C,A], [G,G,T,A,A,T,C],
  [G,G,T,A,C,C,A], [G,G,T,C,T,G,G], [G,G,T,G,A,C,G],
  [G,G,T,G,G,T,A], [G,G,T,T,C,A,C], [G,G,T,T,T,C,T],
  [G,T,A,A,A,T,G], [G,T,A,A,C,A,A], [G,T,A,C,C,C,G],
  [G,T,A,C,T,T,C], [G,T,A,G,G,T,T], [G,T,A,G,T,C,A],
  [G,T,A,T,A,C,C], [G,T,A,T,G,G,A], [G,T,C,A,G,A,C],
  [G,T,C,A,T,C,T], [G,T,C,C,G,G,T], [G,T,C,G,A,G,G],
  [G,T,C,T,T,A,G], [G,T,G,A,T,G,C], [G,T,G,C,A,C,A],
  [G,T,G,C,G,T,G], [G,T,G,G,C,G,A], [G,T,G,G,G,C,C],
  [G,T,G,T,C,T,C], [G,T,T,A,A,G,A], [G,T,T,C,C,A,T],
  [G,T,T,G,A,A,C], [G,T,T,G,T,G,T], [G,T,T,T,A,T,T],
  [G,T,T,T,G,C,G], [T,A,A,A,A,G,A], [T,A,A,A,G,T,T],
  [T,A,A,C,C,C,A], [T,A,A,C,G,G,C], [T,A,A,T,A,C,G],
  [T,A,A,T,T,G,T], [T,A,C,A,T,G,C], [T,A,C,C,G,C,T],
  [T,A,C,C,T,T,G], [T,A,C,G,C,G,G], [T,A,C,G,T,A,A],
  [T,A,C,T,C,A,T], [T,A,G,A,A,T,C], [T,A,G,A,G,G,G],
  [T,A,G,C,A,A,A], [T,A,G,G,C,T,A], [T,A,G,G,T,C,G],
  [T,A,T,A,T,C,A], [T,A,T,C,C,A,C], [T,A,T,G,A,T,T],
  [T,A,T,G,G,C,C], [T,A,T,T,G,A,G], [T,A,T,T,T,T,C],
  [T,C,A,A,A,C,T], [T,C,A,C,A,G,G], [T,C,A,C,T,T,A],
  [T,C,A,G,C,C,G], [T,C,A,G,G,G,T], [T,C,A,T,C,G,A],
  [T,C,A,T,T,C,C], [T,C,C,A,A,T,A], [T,C,C,C,A,C,C],
  [T,C,C,C,T,G,T], [T,C,C,G,G,A,C], [T,C,C,T,A,A,G],
  [T,C,C,T,C,T,C], [T,C,G,A,C,G,C], [T,C,G,A,T,A,G],
  [T,C,G,C,C,A,T], [T,C,G,G,T,T,C], [T,C,G,T,A,T,T],
  [T,C,T,A,C,T,G], [T,C,T,C,G,C,G], [T,C,T,G,A,G,A],
  [T,C,T,G,T,C,T], [T,C,T,T,G,T,A], [T,C,T,T,T,G,G],
  [T,G,A,A,C,A,G], [T,G,A,A,G,C,C], [T,G,A,C,A,A,C],
  [T,G,A,C,T,C,G], [T,G,A,G,T,G,A], [T,G,A,T,C,T,T],
  [T,G,C,A,C,G,T], [T,G,C,C,C,A,A], [T,G,C,G,A,T,C],
  [T,G,C,G,G,C,A], [T,G,C,T,G,G,G], [T,G,C,T,T,A,C],
  [T,G,G,C,C,T,G], [T,G,G,C,G,G,T], [T,G,G,G,A,C,T],
  [T,G,G,G,G,A,G], [T,G,G,T,A,G,C], [T,G,G,T,T,T,A],
  [T,G,T,A,A,G,G], [T,G,T,A,G,A,A], [T,G,T,C,A,T,A],
  [T,G,T,C,C,C,T], [T,G,T,G,C,G,C], [T,G,T,G,T,T,G],
  [T,G,T,T,A,A,T], [T,T,A,A,C,T,C], [T,T,A,C,A,T,T],
  [T,T,A,G,A,G,C], [T,T,A,G,T,A,T], [T,T,A,T,A,A,A],
  [T,T,A,T,G,C,T], [T,T,A,T,T,T,G], [T,T,C,A,A,C,G],
  [T,T,C,A,G,G,A], [T,T,C,C,C,G,C], [T,T,C,C,G,A,G],
  [T,T,C,G,C,T,T], [T,T,C,T,A,G,T], [T,T,C,T,T,C,A],
  [T,T,G,A,A,A,T], [T,T,G,A,C,C,A], [T,T,G,C,T,C,C],
  [T,T,G,G,A,T,G], [T,T,G,T,C,G,G], [T,T,G,T,G,A,C],
  [T,T,T,A,T,A,C], [T,T,T,C,G,T,C], [T,T,T,C,T,G,A],
  [T,T,T,G,C,A,A], [T,T,T,G,G,G,G], [T,T,T,T,C,C,C]
]

set_option maxHeartbeats 4000000 in
/-- All 375 balls are disjoint. Lean reduces this expression in the kernel. -/
theorem checked : check words = true := by decide +kernel

/-- A pair attaining distance three, by three substitutions. -/
theorem attained :
    ∃ x ∈ words, ∃ y ∈ words, x ≠ y ∧ Edits 3 x y := by
  refine ⟨[A,A,A,C,A,C,C], List.mem_cons_self, [A,A,A,C,G,A,T],
          List.mem_cons_of_mem _ (List.mem_cons_self), ?_, ?_⟩
  · decide
  · have h₁ : Near [A,A,A,C,A,C,C] [A,A,A,C,G,C,C] :=
      .keep A (.keep A (.keep A (.keep C (.sub A G _))))
    have h₂ : Near [A,A,A,C,G,C,C] [A,A,A,C,G,A,C] :=
      .keep A (.keep A (.keep A (.keep C (.keep G (.sub C A _)))))
    have h₃ : Near [A,A,A,C,G,A,C] [A,A,A,C,G,A,T] :=
      .keep A (.keep A (.keep A (.keep C (.keep G (.keep A (.sub C T _))))))
    exact .step h₁ (.step h₂ (.step h₃ (.nil _)))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 8192 in
theorem coverage_checked : coverage words = intervalMask 16384 := by decide +kernel

/-- The witness is a maximal code with exact minimum distance three. -/
theorem lower_bound :
    ∃ C : List Word, C.length = 375 ∧ C.Nodup ∧
      (∀ x ∈ C, x.length = 7) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ n, Edits n x y → 3 ≤ n) ∧
      (∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ Edits 3 x y) ∧
      (∀ w : Word, w.length = 7 → ∃ x ∈ C, Edits 2 x w) := by
  obtain ⟨lengths, pw⟩ := sound checked
  obtain ⟨distinct, distance⟩ := separate pw
  exact ⟨words, by decide +kernel, distinct, lengths, distance, attained, covered words coverage_checked⟩

#print axioms lower_bound
end Code375b
