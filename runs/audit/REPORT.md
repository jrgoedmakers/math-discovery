# Periodic integer recurrences

For consecutive terms x and y, the next term is a·y − x when y ≥ 0 and b·y − x otherwise.
Lean verified that f(n+k) = f(n) for every natural index and arbitrary integer initial values.
The period k need not be minimal.

| Lean theorem | a | b | k |
|---|---:|---:|---:|
| cycle_1 | -3 | -1 | 12 |
| cycle_2 | -2 | -1 | 8 |
| cycle_3 | -1 | -3 | 12 |
| cycle_4 | -1 | -2 | 8 |
| cycle_5 | -1 | 0 | 7 |
| cycle_6 | -1 | 1 | 9 |
| cycle_7 | 0 | -1 | 7 |
| cycle_8 | 0 | 1 | 5 |
| cycle_9 | 0 | 1 | 10 |
| cycle_10 | 1 | -1 | 9 |
| cycle_11 | 1 | 0 | 5 |
| cycle_12 | 1 | 0 | 10 |

Exhaustive enumeration covered all 792 triples in the specified bounds.
We ranked by total absolute return error on five pairs, then challenged zero-error
candidates on all 441 integer pairs in [−10,10]². The search rejected 780
with explicit witnesses. The proof splits on signs and uses integer arithmetic.
These results apply within the stated search bounds and establish no novelty.

The (1, −1) case is a [known period-nine example](https://ueaeprints.uea.ac.uk/id/eprint/38238/1/2012GriffithsJMSc.pdf#page=18).
Negating the sequence exchanges the two slopes. Bibliography matches require human review.
