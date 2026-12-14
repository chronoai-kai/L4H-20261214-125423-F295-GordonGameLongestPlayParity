import Target

theorem gordonTurnParity (m : ℕ) : gordonWhiteToMove m = false ↔ Odd m := by
  induction m with
  | zero => simp [gordonWhiteToMove]
  | succ m ih =>
    rw [gordonWhiteToMove, Nat.odd_add_one]
    cases h : gordonWhiteToMove m <;> simp_all

theorem gordonLongestIsTerminal {G : Type*} {advance : G → G → G}
    {identity : G} {best : List G} (h : gordonLongest advance identity best) :
    gordonTerminal advance identity best := by
  intro step legal
  have hlen := h.2 (best ++ [step]) legal
  simp at hlen

theorem gordonLongestWinner {G : Type*} {advance : G → G → G}
    {identity : G} {best : List G} (h : gordonLongest advance identity best) :
    gordonWhiteWins advance identity best ↔ Odd best.length := by
  simp only [gordonWhiteWins, gordonLongestIsTerminal h, true_and, gordonTurnParity]


theorem gordonPlayBound {G : Type*} [Fintype G] {advance : G → G → G}
    {identity : G} {play : List G} (h : terracePlay advance identity play) :
    play.length + 1 ≤ Fintype.card G := by
  have hcard := h.2.2.length_le_card
  simpa [terracePositions, List.length_scanl] using hcard

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro G _ _
  constructor
  · let P := fun n : ℕ => ∃ play : List G, terracePlay (· * ·) 1 play ∧ play.length = n
    have hzero : P 0 := ⟨[], by simp [terracePlay, terracePositions], rfl⟩
    obtain ⟨best, legal, hlen⟩ :=
      Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card G)) hzero
    refine ⟨best, legal, ?_⟩
    intro play hplay
    have hbound : play.length ≤ Fintype.card G := by
      have := gordonPlayBound hplay
      omega
    rw [hlen]
    exact Nat.le_findGreatest hbound ⟨play, hplay, rfl⟩
  · intro best hbest
    refine ⟨gordonLongestIsTerminal hbest, gordonLongestWinner hbest, ?_⟩
    rintro ⟨full, legal, fullLength⟩
    have hle := hbest.2 full legal
    have hge := gordonPlayBound hbest.1
    have length : best.length + 1 = Fintype.card G := by omega
    refine ⟨length, (gordonLongestWinner hbest).trans ?_⟩
    rw [← length, Nat.even_add_one, Nat.not_even_iff_odd]
