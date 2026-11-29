import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R3.H2.
-- Its statement is identical to the already proved step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R3.H2,
-- so the proof merged there (author: Shiva Pochampally) is reproduced unchanged. Submitted by @crispy-09; the mathematics is not mine.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3.H2 := by
  intro m p hm hp hmp
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have h1 : m.descFactorial 9 ∣ m.factorial :=
    ⟨(m - 9).factorial, by rw [mul_comm]; exact (Nat.factorial_mul_descFactorial (by omega)).symm⟩
  have := (hp.dvd_factorial).1 (hd.trans h1)
  omega
