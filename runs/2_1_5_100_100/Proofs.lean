import Std

theorem stride_1 (f : Nat → Int)
    (h : ∀ t, f (t + 2) = (2) * f (t + 1) + (1) * f t) (n : Nat) :
    f (n + 2) = (2) * f (n + 1) + (1) * f n := by
  have e0 : f (n + 2) = (2) * f (n + 1) + (1) * f (n + 0) := h (n + 0)
  simp only [Nat.add_zero] at *
  omega
#print axioms stride_1

theorem stride_2 (f : Nat → Int)
    (h : ∀ t, f (t + 2) = (2) * f (t + 1) + (1) * f t) (n : Nat) :
    f (n + 4) = (6) * f (n + 2) + (-1) * f n := by
  have e0 : f (n + 2) = (2) * f (n + 1) + (1) * f (n + 0) := h (n + 0)
  have e1 : f (n + 3) = (2) * f (n + 2) + (1) * f (n + 1) := h (n + 1)
  have e2 : f (n + 4) = (2) * f (n + 3) + (1) * f (n + 2) := h (n + 2)
  simp only [Nat.add_zero] at *
  omega
#print axioms stride_2

theorem stride_3 (f : Nat → Int)
    (h : ∀ t, f (t + 2) = (2) * f (t + 1) + (1) * f t) (n : Nat) :
    f (n + 6) = (14) * f (n + 3) + (1) * f n := by
  have e0 : f (n + 2) = (2) * f (n + 1) + (1) * f (n + 0) := h (n + 0)
  have e1 : f (n + 3) = (2) * f (n + 2) + (1) * f (n + 1) := h (n + 1)
  have e2 : f (n + 4) = (2) * f (n + 3) + (1) * f (n + 2) := h (n + 2)
  have e3 : f (n + 5) = (2) * f (n + 4) + (1) * f (n + 3) := h (n + 3)
  have e4 : f (n + 6) = (2) * f (n + 5) + (1) * f (n + 4) := h (n + 4)
  simp only [Nat.add_zero] at *
  omega
#print axioms stride_3

theorem stride_4 (f : Nat → Int)
    (h : ∀ t, f (t + 2) = (2) * f (t + 1) + (1) * f t) (n : Nat) :
    f (n + 8) = (34) * f (n + 4) + (-1) * f n := by
  have e0 : f (n + 2) = (2) * f (n + 1) + (1) * f (n + 0) := h (n + 0)
  have e1 : f (n + 3) = (2) * f (n + 2) + (1) * f (n + 1) := h (n + 1)
  have e2 : f (n + 4) = (2) * f (n + 3) + (1) * f (n + 2) := h (n + 2)
  have e3 : f (n + 5) = (2) * f (n + 4) + (1) * f (n + 3) := h (n + 3)
  have e4 : f (n + 6) = (2) * f (n + 5) + (1) * f (n + 4) := h (n + 4)
  have e5 : f (n + 7) = (2) * f (n + 6) + (1) * f (n + 5) := h (n + 5)
  have e6 : f (n + 8) = (2) * f (n + 7) + (1) * f (n + 6) := h (n + 6)
  simp only [Nat.add_zero] at *
  omega
#print axioms stride_4

theorem stride_5 (f : Nat → Int)
    (h : ∀ t, f (t + 2) = (2) * f (t + 1) + (1) * f t) (n : Nat) :
    f (n + 10) = (82) * f (n + 5) + (1) * f n := by
  have e0 : f (n + 2) = (2) * f (n + 1) + (1) * f (n + 0) := h (n + 0)
  have e1 : f (n + 3) = (2) * f (n + 2) + (1) * f (n + 1) := h (n + 1)
  have e2 : f (n + 4) = (2) * f (n + 3) + (1) * f (n + 2) := h (n + 2)
  have e3 : f (n + 5) = (2) * f (n + 4) + (1) * f (n + 3) := h (n + 3)
  have e4 : f (n + 6) = (2) * f (n + 5) + (1) * f (n + 4) := h (n + 4)
  have e5 : f (n + 7) = (2) * f (n + 6) + (1) * f (n + 5) := h (n + 5)
  have e6 : f (n + 8) = (2) * f (n + 7) + (1) * f (n + 6) := h (n + 6)
  have e7 : f (n + 9) = (2) * f (n + 8) + (1) * f (n + 7) := h (n + 7)
  have e8 : f (n + 10) = (2) * f (n + 9) + (1) * f (n + 8) := h (n + 8)
  simp only [Nat.add_zero] at *
  omega
#print axioms stride_5
