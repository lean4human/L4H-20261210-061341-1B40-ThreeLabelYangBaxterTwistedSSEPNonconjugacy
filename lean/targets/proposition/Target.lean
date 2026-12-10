import Mathlib

open scoped BigOperators

abbrev Eq612Markov.Configuration (L : ℕ) := Fin L → Fin 3

def Eq612Markov.nextSite {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def Eq612Markov.localPerm (a b : Fin 3) : Fin 3 :=
  if a = 1 then b else Equiv.swap (0 : Fin 3) 2 b

def Eq612Markov.r (a b : Fin 3) : Fin 3 × Fin 3 :=
  (Eq612Markov.localPerm a b, Eq612Markov.localPerm b a)

def Eq612Markov.twistedRule {L : ℕ} (f : Equiv.Perm (Fin 3))
    (i : Fin L) (a b : Fin 3) : Fin 3 × Fin 3 :=
  if i.val + 1 = L then (f b, f.symm a) else (b, a)

def Eq612Markov.move {L : ℕ} (rule : Fin L → Fin 3 → Fin 3 → Fin 3 × Fin 3)
    (i : Fin L) (x : Eq612Markov.Configuration L) : Eq612Markov.Configuration L :=
  let j := Eq612Markov.nextSite i
  let (a, b) := rule i (x i) (x j)
  Function.update (Function.update x i a) j b

noncomputable def Eq612Markov.generator {L : ℕ}
    (rule : Fin L → Fin 3 → Fin 3 → Fin 3 × Fin 3) :
    Matrix (Eq612Markov.Configuration L) (Eq612Markov.Configuration L) ℝ := by
  classical
  exact fun y x => ∑ i : Fin L,
    ((if Eq612Markov.move rule i x = y then (1 : ℝ) else 0) -
      (if x = y then 1 else 0))

def wishpool_target_prop : Prop := by
  classical
  exact ∀ L : ℕ, 4 ≤ L → ∀ f : Equiv.Perm (Fin 3),
    ¬ ∃ S T : Matrix (Eq612Markov.Configuration L) (Eq612Markov.Configuration L) ℝ,
      S * T = 1 ∧ T * S = 1 ∧
        S * Eq612Markov.generator (L := L) (fun _ => Eq612Markov.r) =
          Eq612Markov.generator (Eq612Markov.twistedRule (L := L) f) * S
