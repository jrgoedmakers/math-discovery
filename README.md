# Math Discovery

A reproducible experiment in finding and proving integer recurrence identities.
Python proposes and challenges formulas. Lean 4 checks the surviving statements.

## Can an evolutionary search find every periodic family in a small box?

For two consecutive terms x and y, generate the next term by taking **a·y − x**
if y ≥ 0, or **b·y − x** otherwise. Search unequal integer slopes from −4 to 4
and return times k from 2 through 12. A hit means that every sequence returns
after k steps, for any integer starting pair.

| Search | Distinct triples tested | Counterexamples | Lean proofs |
|---|---:|---:|---:|
| [Evolution, seed 42](runs/cycles_42_40/REPORT.md) | 502 | 492 | 10 |
| [Complete enumeration](runs/audit/REPORT.md) | 792 | 780 | 12 |

The evolutionary run missed (−3, −1, 12) and (−2, −1, 8). Negating all terms
swaps the slopes, so both have equivalents among the ten hits. Period 10
also repeats period 5. Counting each unordered slope pair once leaves **five
families**, all represented in the evolutionary run.

| Slopes in either order | Shortest universal period |
|---|---:|
| 0, 1 | 5 |
| −1, 0 | 7 |
| −2, −1 | 8 |
| −1, 1 | 9 |
| −3, −1 | 12 |

Each shorter period from 2 onward has a concrete counterexample in
[the audit data](runs/audit/search.json). Period 1 fails for initial pair (0,1).
Individual orbits can have shorter periods. For example, (0,0) stays fixed.
A witness [x,y,u,v] records the start and the unequal pair after k updates.

This is a benchmark, with no claim of novelty. The period-nine case is
[documented in the literature](https://ueaeprints.uea.ac.uk/id/eprint/38238/1/2012GriffithsJMSc.pdf#page=18).
[Crossref leads](runs/cycles_42_40/references.json) are unreviewed search results.

## Reproduce

Use Python 3.10+ and Lean 4.14.0 on PATH (or the local Linux release directory).
With elan installed, the included lean-toolchain file selects the version.
No third-party Python packages are needed.

```sh
python3 cycles.py
python3 cycles.py --audit
python3 -m unittest
lean runs/audit/Cycles.lean
```

Each generation keeps up to 12 lowest-error parents and uses crossover
and random replacement of individual coefficients to refill 48 slots.
Five starting pairs determine fitness. The 441-pair grid includes these
five. Lean generalizes the check to arbitrary indices by splitting the
recurrence on each sign and solving the resulting linear arithmetic goals.

Use `python3 cycles.py --literature` to refresh the fixed topical Crossref query.
For optional local background runs use `python3 sweep.py`. Each new seed gets
its own directory. Stop with Ctrl+C. This never pushes results to GitHub.

## Linear recurrence experiments


```sh
python3 discover.py
python3 discover.py --p 2 --strides 5 --bound 100
```

For f(n+2) = p f(n+1) + q f(n), search for
f(n+2k) = a f(n+k) + b f(n). The search uses initial values 0 and 1,
strides 1 through --strides and both coefficients from -bound to bound.
It fits n=0, then tries to falsify each candidate through n=trials-1.
Runtime grows quadratically with the coefficient bound.

Lean combines shifted recurrence equations using integer arithmetic.
Its theorem covers every natural n and arbitrary integer starting values.
Only a successful batch verifies all survivors. A failure can indicate an
insufficient tactic or a false generalization. Check lean.log for details.

Each run replaces results in runs/p_q_strides_bound_trials. See results.json
for witnesses and references, Proofs.lean for exact statements and lean.log
for axiom reports. To independently recheck the first run use

```sh
lean-4.14.0-linux/bin/lean runs/1_1_8_50_100/Proofs.lean
```

The built-in literature check matches Fibonacci strides against the
[Lucas recurrence](https://www.fq.math.ca/Scanned/29-2/klein.pdf#page=3).
Other results need literature review. No novelty is implied.
