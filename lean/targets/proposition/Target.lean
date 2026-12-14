import Mathlib

def terracePositions {G : Type*} (advance : G → G → G) (identity : G)
    (steps : List G) : List G :=
  steps.scanl advance identity

def terracePlay {G : Type*} (advance : G → G → G) (identity : G)
    (steps : List G) : Prop :=
  steps.Nodup ∧ identity ∉ steps ∧ (terracePositions advance identity steps).Nodup

def gordonWhiteToMove : ℕ → Bool
  | 0 => true
  | m + 1 => !(gordonWhiteToMove m)

def gordonTerminal {G : Type*} (advance : G → G → G) (identity : G)
    (steps : List G) : Prop :=
  ∀ step, ¬ terracePlay advance identity (steps ++ [step])

def gordonWhiteWins {G : Type*} (advance : G → G → G) (identity : G)
    (steps : List G) : Prop :=
  gordonTerminal advance identity steps ∧ gordonWhiteToMove steps.length = false

def gordonLongest {G : Type*} (advance : G → G → G) (identity : G)
    (best : List G) : Prop :=
  terracePlay advance identity best ∧
    ∀ play, terracePlay advance identity play → play.length ≤ best.length

def gordonHasFullTerrace {G : Type*} [Fintype G] (advance : G → G → G)
    (identity : G) : Prop :=
  ∃ steps, terracePlay advance identity steps ∧ steps.length + 1 = Fintype.card G

def wishpool_target_prop : Prop :=
  ∀ (G : Type) [Group G] [Fintype G],
    (∃ best, gordonLongest (· * ·) (1 : G) best) ∧
    (∀ best, gordonLongest (· * ·) (1 : G) best →
      gordonTerminal (· * ·) (1 : G) best ∧
      (gordonWhiteWins (· * ·) (1 : G) best ↔ Odd best.length) ∧
      (gordonHasFullTerrace (· * ·) (1 : G) →
        best.length + 1 = Fintype.card G ∧
        (gordonWhiteWins (· * ·) (1 : G) best ↔ Even (Fintype.card G))))
