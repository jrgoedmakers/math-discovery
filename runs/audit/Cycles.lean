import Std
set_option maxHeartbeats 8000000

theorem cycle_1 (f : Nat → Int) (n : Nat)
    (h : ∀ i, f (i+2) = (if 0 ≤ f (i+1) then (-3) else (-1)) * f (i+1) - f i) :
    f (n+12) = f n := by
  have e0 : f (n+2) = (if 0 ≤ f (n+1) then (-3) else (-1)) * f (n+1) - f (n+0) := h (n+0)
  have e1 : f (n+3) = (if 0 ≤ f (n+2) then (-3) else (-1)) * f (n+2) - f (n+1) := h (n+1)
  have e2 : f (n+4) = (if 0 ≤ f (n+3) then (-3) else (-1)) * f (n+3) - f (n+2) := h (n+2)
  have e3 : f (n+5) = (if 0 ≤ f (n+4) then (-3) else (-1)) * f (n+4) - f (n+3) := h (n+3)
  have e4 : f (n+6) = (if 0 ≤ f (n+5) then (-3) else (-1)) * f (n+5) - f (n+4) := h (n+4)
  have e5 : f (n+7) = (if 0 ≤ f (n+6) then (-3) else (-1)) * f (n+6) - f (n+5) := h (n+5)
  have e6 : f (n+8) = (if 0 ≤ f (n+7) then (-3) else (-1)) * f (n+7) - f (n+6) := h (n+6)
  have e7 : f (n+9) = (if 0 ≤ f (n+8) then (-3) else (-1)) * f (n+8) - f (n+7) := h (n+7)
  have e8 : f (n+10) = (if 0 ≤ f (n+9) then (-3) else (-1)) * f (n+9) - f (n+8) := h (n+8)
  have e9 : f (n+11) = (if 0 ≤ f (n+10) then (-3) else (-1)) * f (n+10) - f (n+9) := h (n+9)
  have e10 : f (n+12) = (if 0 ≤ f (n+11) then (-3) else (-1)) * f (n+11) - f (n+10) := h (n+10)
  simp only [Nat.add_zero] at *
  all_goals split at e0 <;> try omega
  all_goals split at e1 <;> try omega
  all_goals split at e2 <;> try omega
  all_goals split at e3 <;> try omega
  all_goals split at e4 <;> try omega
  all_goals split at e5 <;> try omega
  all_goals split at e6 <;> try omega
  all_goals split at e7 <;> try omega
  all_goals split at e8 <;> try omega
  all_goals split at e9 <;> try omega
  all_goals split at e10 <;> try omega
#print axioms cycle_1

theorem cycle_2 (f : Nat → Int) (n : Nat)
    (h : ∀ i, f (i+2) = (if 0 ≤ f (i+1) then (-2) else (-1)) * f (i+1) - f i) :
    f (n+8) = f n := by
  have e0 : f (n+2) = (if 0 ≤ f (n+1) then (-2) else (-1)) * f (n+1) - f (n+0) := h (n+0)
  have e1 : f (n+3) = (if 0 ≤ f (n+2) then (-2) else (-1)) * f (n+2) - f (n+1) := h (n+1)
  have e2 : f (n+4) = (if 0 ≤ f (n+3) then (-2) else (-1)) * f (n+3) - f (n+2) := h (n+2)
  have e3 : f (n+5) = (if 0 ≤ f (n+4) then (-2) else (-1)) * f (n+4) - f (n+3) := h (n+3)
  have e4 : f (n+6) = (if 0 ≤ f (n+5) then (-2) else (-1)) * f (n+5) - f (n+4) := h (n+4)
  have e5 : f (n+7) = (if 0 ≤ f (n+6) then (-2) else (-1)) * f (n+6) - f (n+5) := h (n+5)
  have e6 : f (n+8) = (if 0 ≤ f (n+7) then (-2) else (-1)) * f (n+7) - f (n+6) := h (n+6)
  simp only [Nat.add_zero] at *
  all_goals split at e0 <;> try omega
  all_goals split at e1 <;> try omega
  all_goals split at e2 <;> try omega
  all_goals split at e3 <;> try omega
  all_goals split at e4 <;> try omega
  all_goals split at e5 <;> try omega
  all_goals split at e6 <;> try omega
#print axioms cycle_2

theorem cycle_3 (f : Nat → Int) (n : Nat)
    (h : ∀ i, f (i+2) = (if 0 ≤ f (i+1) then (-1) else (-3)) * f (i+1) - f i) :
    f (n+12) = f n := by
  have e0 : f (n+2) = (if 0 ≤ f (n+1) then (-1) else (-3)) * f (n+1) - f (n+0) := h (n+0)
  have e1 : f (n+3) = (if 0 ≤ f (n+2) then (-1) else (-3)) * f (n+2) - f (n+1) := h (n+1)
  have e2 : f (n+4) = (if 0 ≤ f (n+3) then (-1) else (-3)) * f (n+3) - f (n+2) := h (n+2)
  have e3 : f (n+5) = (if 0 ≤ f (n+4) then (-1) else (-3)) * f (n+4) - f (n+3) := h (n+3)
  have e4 : f (n+6) = (if 0 ≤ f (n+5) then (-1) else (-3)) * f (n+5) - f (n+4) := h (n+4)
  have e5 : f (n+7) = (if 0 ≤ f (n+6) then (-1) else (-3)) * f (n+6) - f (n+5) := h (n+5)
  have e6 : f (n+8) = (if 0 ≤ f (n+7) then (-1) else (-3)) * f (n+7) - f (n+6) := h (n+6)
  have e7 : f (n+9) = (if 0 ≤ f (n+8) then (-1) else (-3)) * f (n+8) - f (n+7) := h (n+7)
  have e8 : f (n+10) = (if 0 ≤ f (n+9) then (-1) else (-3)) * f (n+9) - f (n+8) := h (n+8)
  have e9 : f (n+11) = (if 0 ≤ f (n+10) then (-1) else (-3)) * f (n+10) - f (n+9) := h (n+9)
  have e10 : f (n+12) = (if 0 ≤ f (n+11) then (-1) else (-3)) * f (n+11) - f (n+10) := h (n+10)
  simp only [Nat.add_zero] at *
  all_goals split at e0 <;> try omega
  all_goals split at e1 <;> try omega
  all_goals split at e2 <;> try omega
  all_goals split at e3 <;> try omega
  all_goals split at e4 <;> try omega
  all_goals split at e5 <;> try omega
  all_goals split at e6 <;> try omega
  all_goals split at e7 <;> try omega
  all_goals split at e8 <;> try omega
  all_goals split at e9 <;> try omega
  all_goals split at e10 <;> try omega
#print axioms cycle_3

theorem cycle_4 (f : Nat → Int) (n : Nat)
    (h : ∀ i, f (i+2) = (if 0 ≤ f (i+1) then (-1) else (-2)) * f (i+1) - f i) :
    f (n+8) = f n := by
  have e0 : f (n+2) = (if 0 ≤ f (n+1) then (-1) else (-2)) * f (n+1) - f (n+0) := h (n+0)
  have e1 : f (n+3) = (if 0 ≤ f (n+2) then (-1) else (-2)) * f (n+2) - f (n+1) := h (n+1)
  have e2 : f (n+4) = (if 0 ≤ f (n+3) then (-1) else (-2)) * f (n+3) - f (n+2) := h (n+2)
  have e3 : f (n+5) = (if 0 ≤ f (n+4) then (-1) else (-2)) * f (n+4) - f (n+3) := h (n+3)
  have e4 : f (n+6) = (if 0 ≤ f (n+5) then (-1) else (-2)) * f (n+5) - f (n+4) := h (n+4)
  have e5 : f (n+7) = (if 0 ≤ f (n+6) then (-1) else (-2)) * f (n+6) - f (n+5) := h (n+5)
  have e6 : f (n+8) = (if 0 ≤ f (n+7) then (-1) else (-2)) * f (n+7) - f (n+6) := h (n+6)
  simp only [Nat.add_zero] at *
  all_goals split at e0 <;> try omega
  all_goals split at e1 <;> try omega
  all_goals split at e2 <;> try omega
  all_goals split at e3 <;> try omega
  all_goals split at e4 <;> try omega
  all_goals split at e5 <;> try omega
  all_goals split at e6 <;> try omega
#print axioms cycle_4

theorem cycle_5 (f : Nat → Int) (n : Nat)
    (h : ∀ i, f (i+2) = (if 0 ≤ f (i+1) then (-1) else (0)) * f (i+1) - f i) :
    f (n+7) = f n := by
  have e0 : f (n+2) = (if 0 ≤ f (n+1) then (-1) else (0)) * f (n+1) - f (n+0) := h (n+0)
  have e1 : f (n+3) = (if 0 ≤ f (n+2) then (-1) else (0)) * f (n+2) - f (n+1) := h (n+1)
  have e2 : f (n+4) = (if 0 ≤ f (n+3) then (-1) else (0)) * f (n+3) - f (n+2) := h (n+2)
  have e3 : f (n+5) = (if 0 ≤ f (n+4) then (-1) else (0)) * f (n+4) - f (n+3) := h (n+3)
  have e4 : f (n+6) = (if 0 ≤ f (n+5) then (-1) else (0)) * f (n+5) - f (n+4) := h (n+4)
  have e5 : f (n+7) = (if 0 ≤ f (n+6) then (-1) else (0)) * f (n+6) - f (n+5) := h (n+5)
  simp only [Nat.add_zero] at *
  all_goals split at e0 <;> try omega
  all_goals split at e1 <;> try omega
  all_goals split at e2 <;> try omega
  all_goals split at e3 <;> try omega
  all_goals split at e4 <;> try omega
  all_goals split at e5 <;> try omega
#print axioms cycle_5

theorem cycle_6 (f : Nat → Int) (n : Nat)
    (h : ∀ i, f (i+2) = (if 0 ≤ f (i+1) then (-1) else (1)) * f (i+1) - f i) :
    f (n+9) = f n := by
  have e0 : f (n+2) = (if 0 ≤ f (n+1) then (-1) else (1)) * f (n+1) - f (n+0) := h (n+0)
  have e1 : f (n+3) = (if 0 ≤ f (n+2) then (-1) else (1)) * f (n+2) - f (n+1) := h (n+1)
  have e2 : f (n+4) = (if 0 ≤ f (n+3) then (-1) else (1)) * f (n+3) - f (n+2) := h (n+2)
  have e3 : f (n+5) = (if 0 ≤ f (n+4) then (-1) else (1)) * f (n+4) - f (n+3) := h (n+3)
  have e4 : f (n+6) = (if 0 ≤ f (n+5) then (-1) else (1)) * f (n+5) - f (n+4) := h (n+4)
  have e5 : f (n+7) = (if 0 ≤ f (n+6) then (-1) else (1)) * f (n+6) - f (n+5) := h (n+5)
  have e6 : f (n+8) = (if 0 ≤ f (n+7) then (-1) else (1)) * f (n+7) - f (n+6) := h (n+6)
  have e7 : f (n+9) = (if 0 ≤ f (n+8) then (-1) else (1)) * f (n+8) - f (n+7) := h (n+7)
  simp only [Nat.add_zero] at *
  all_goals split at e0 <;> try omega
  all_goals split at e1 <;> try omega
  all_goals split at e2 <;> try omega
  all_goals split at e3 <;> try omega
  all_goals split at e4 <;> try omega
  all_goals split at e5 <;> try omega
  all_goals split at e6 <;> try omega
  all_goals split at e7 <;> try omega
#print axioms cycle_6

theorem cycle_7 (f : Nat → Int) (n : Nat)
    (h : ∀ i, f (i+2) = (if 0 ≤ f (i+1) then (0) else (-1)) * f (i+1) - f i) :
    f (n+7) = f n := by
  have e0 : f (n+2) = (if 0 ≤ f (n+1) then (0) else (-1)) * f (n+1) - f (n+0) := h (n+0)
  have e1 : f (n+3) = (if 0 ≤ f (n+2) then (0) else (-1)) * f (n+2) - f (n+1) := h (n+1)
  have e2 : f (n+4) = (if 0 ≤ f (n+3) then (0) else (-1)) * f (n+3) - f (n+2) := h (n+2)
  have e3 : f (n+5) = (if 0 ≤ f (n+4) then (0) else (-1)) * f (n+4) - f (n+3) := h (n+3)
  have e4 : f (n+6) = (if 0 ≤ f (n+5) then (0) else (-1)) * f (n+5) - f (n+4) := h (n+4)
  have e5 : f (n+7) = (if 0 ≤ f (n+6) then (0) else (-1)) * f (n+6) - f (n+5) := h (n+5)
  simp only [Nat.add_zero] at *
  all_goals split at e0 <;> try omega
  all_goals split at e1 <;> try omega
  all_goals split at e2 <;> try omega
  all_goals split at e3 <;> try omega
  all_goals split at e4 <;> try omega
  all_goals split at e5 <;> try omega
#print axioms cycle_7

theorem cycle_8 (f : Nat → Int) (n : Nat)
    (h : ∀ i, f (i+2) = (if 0 ≤ f (i+1) then (0) else (1)) * f (i+1) - f i) :
    f (n+5) = f n := by
  have e0 : f (n+2) = (if 0 ≤ f (n+1) then (0) else (1)) * f (n+1) - f (n+0) := h (n+0)
  have e1 : f (n+3) = (if 0 ≤ f (n+2) then (0) else (1)) * f (n+2) - f (n+1) := h (n+1)
  have e2 : f (n+4) = (if 0 ≤ f (n+3) then (0) else (1)) * f (n+3) - f (n+2) := h (n+2)
  have e3 : f (n+5) = (if 0 ≤ f (n+4) then (0) else (1)) * f (n+4) - f (n+3) := h (n+3)
  simp only [Nat.add_zero] at *
  all_goals split at e0 <;> try omega
  all_goals split at e1 <;> try omega
  all_goals split at e2 <;> try omega
  all_goals split at e3 <;> try omega
#print axioms cycle_8

theorem cycle_9 (f : Nat → Int) (n : Nat)
    (h : ∀ i, f (i+2) = (if 0 ≤ f (i+1) then (0) else (1)) * f (i+1) - f i) :
    f (n+10) = f n := by
  have e0 : f (n+2) = (if 0 ≤ f (n+1) then (0) else (1)) * f (n+1) - f (n+0) := h (n+0)
  have e1 : f (n+3) = (if 0 ≤ f (n+2) then (0) else (1)) * f (n+2) - f (n+1) := h (n+1)
  have e2 : f (n+4) = (if 0 ≤ f (n+3) then (0) else (1)) * f (n+3) - f (n+2) := h (n+2)
  have e3 : f (n+5) = (if 0 ≤ f (n+4) then (0) else (1)) * f (n+4) - f (n+3) := h (n+3)
  have e4 : f (n+6) = (if 0 ≤ f (n+5) then (0) else (1)) * f (n+5) - f (n+4) := h (n+4)
  have e5 : f (n+7) = (if 0 ≤ f (n+6) then (0) else (1)) * f (n+6) - f (n+5) := h (n+5)
  have e6 : f (n+8) = (if 0 ≤ f (n+7) then (0) else (1)) * f (n+7) - f (n+6) := h (n+6)
  have e7 : f (n+9) = (if 0 ≤ f (n+8) then (0) else (1)) * f (n+8) - f (n+7) := h (n+7)
  have e8 : f (n+10) = (if 0 ≤ f (n+9) then (0) else (1)) * f (n+9) - f (n+8) := h (n+8)
  simp only [Nat.add_zero] at *
  all_goals split at e0 <;> try omega
  all_goals split at e1 <;> try omega
  all_goals split at e2 <;> try omega
  all_goals split at e3 <;> try omega
  all_goals split at e4 <;> try omega
  all_goals split at e5 <;> try omega
  all_goals split at e6 <;> try omega
  all_goals split at e7 <;> try omega
  all_goals split at e8 <;> try omega
#print axioms cycle_9

theorem cycle_10 (f : Nat → Int) (n : Nat)
    (h : ∀ i, f (i+2) = (if 0 ≤ f (i+1) then (1) else (-1)) * f (i+1) - f i) :
    f (n+9) = f n := by
  have e0 : f (n+2) = (if 0 ≤ f (n+1) then (1) else (-1)) * f (n+1) - f (n+0) := h (n+0)
  have e1 : f (n+3) = (if 0 ≤ f (n+2) then (1) else (-1)) * f (n+2) - f (n+1) := h (n+1)
  have e2 : f (n+4) = (if 0 ≤ f (n+3) then (1) else (-1)) * f (n+3) - f (n+2) := h (n+2)
  have e3 : f (n+5) = (if 0 ≤ f (n+4) then (1) else (-1)) * f (n+4) - f (n+3) := h (n+3)
  have e4 : f (n+6) = (if 0 ≤ f (n+5) then (1) else (-1)) * f (n+5) - f (n+4) := h (n+4)
  have e5 : f (n+7) = (if 0 ≤ f (n+6) then (1) else (-1)) * f (n+6) - f (n+5) := h (n+5)
  have e6 : f (n+8) = (if 0 ≤ f (n+7) then (1) else (-1)) * f (n+7) - f (n+6) := h (n+6)
  have e7 : f (n+9) = (if 0 ≤ f (n+8) then (1) else (-1)) * f (n+8) - f (n+7) := h (n+7)
  simp only [Nat.add_zero] at *
  all_goals split at e0 <;> try omega
  all_goals split at e1 <;> try omega
  all_goals split at e2 <;> try omega
  all_goals split at e3 <;> try omega
  all_goals split at e4 <;> try omega
  all_goals split at e5 <;> try omega
  all_goals split at e6 <;> try omega
  all_goals split at e7 <;> try omega
#print axioms cycle_10

theorem cycle_11 (f : Nat → Int) (n : Nat)
    (h : ∀ i, f (i+2) = (if 0 ≤ f (i+1) then (1) else (0)) * f (i+1) - f i) :
    f (n+5) = f n := by
  have e0 : f (n+2) = (if 0 ≤ f (n+1) then (1) else (0)) * f (n+1) - f (n+0) := h (n+0)
  have e1 : f (n+3) = (if 0 ≤ f (n+2) then (1) else (0)) * f (n+2) - f (n+1) := h (n+1)
  have e2 : f (n+4) = (if 0 ≤ f (n+3) then (1) else (0)) * f (n+3) - f (n+2) := h (n+2)
  have e3 : f (n+5) = (if 0 ≤ f (n+4) then (1) else (0)) * f (n+4) - f (n+3) := h (n+3)
  simp only [Nat.add_zero] at *
  all_goals split at e0 <;> try omega
  all_goals split at e1 <;> try omega
  all_goals split at e2 <;> try omega
  all_goals split at e3 <;> try omega
#print axioms cycle_11

theorem cycle_12 (f : Nat → Int) (n : Nat)
    (h : ∀ i, f (i+2) = (if 0 ≤ f (i+1) then (1) else (0)) * f (i+1) - f i) :
    f (n+10) = f n := by
  have e0 : f (n+2) = (if 0 ≤ f (n+1) then (1) else (0)) * f (n+1) - f (n+0) := h (n+0)
  have e1 : f (n+3) = (if 0 ≤ f (n+2) then (1) else (0)) * f (n+2) - f (n+1) := h (n+1)
  have e2 : f (n+4) = (if 0 ≤ f (n+3) then (1) else (0)) * f (n+3) - f (n+2) := h (n+2)
  have e3 : f (n+5) = (if 0 ≤ f (n+4) then (1) else (0)) * f (n+4) - f (n+3) := h (n+3)
  have e4 : f (n+6) = (if 0 ≤ f (n+5) then (1) else (0)) * f (n+5) - f (n+4) := h (n+4)
  have e5 : f (n+7) = (if 0 ≤ f (n+6) then (1) else (0)) * f (n+6) - f (n+5) := h (n+5)
  have e6 : f (n+8) = (if 0 ≤ f (n+7) then (1) else (0)) * f (n+7) - f (n+6) := h (n+6)
  have e7 : f (n+9) = (if 0 ≤ f (n+8) then (1) else (0)) * f (n+8) - f (n+7) := h (n+7)
  have e8 : f (n+10) = (if 0 ≤ f (n+9) then (1) else (0)) * f (n+9) - f (n+8) := h (n+8)
  simp only [Nat.add_zero] at *
  all_goals split at e0 <;> try omega
  all_goals split at e1 <;> try omega
  all_goals split at e2 <;> try omega
  all_goals split at e3 <;> try omega
  all_goals split at e4 <;> try omega
  all_goals split at e5 <;> try omega
  all_goals split at e6 <;> try omega
  all_goals split at e7 <;> try omega
  all_goals split at e8 <;> try omega
#print axioms cycle_12
