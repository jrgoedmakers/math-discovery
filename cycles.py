"""Evolve periodic piecewise-linear recurrences and generate Lean certificates."""
import argparse
import json
import random
import shutil
import subprocess
from pathlib import Path
from itertools import product
from urllib.parse import urlencode
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
TRAIN = [(1, 0), (0, 1), (-1, 2), (-2, -1), (2, -3)]


def advance(gene, x, y):
    a, b, period = gene
    for _ in range(period):
        x, y = y, (a if y >= 0 else b)*y - x
    return x, y


def fitness(gene):
    return sum(abs(u-x)+abs(v-y) for x, y in TRAIN
               for u, v in [advance(gene, x, y)])


def evolve(seed, generations):
    rng = random.Random(seed)
    def fresh():
        return (*rng.sample(range(-4, 5), 2), rng.randint(2, 12))
    population = {fresh() for _ in range(48)}
    scores = {}
    for _ in range(generations):
        for gene in sorted(population):
            if gene not in scores:
                scores[gene] = fitness(gene)
        elite = sorted(population, key=lambda g: (scores[g], g))[:12]
        population = set(elite)
        while len(population) < 48:
            left, right = rng.choices(elite, k=2)
            child = tuple(rng.choice((x, y, z)) for x, y, z in zip(left, right, fresh()))
            if child[0] != child[1]:
                population.add(child)
    return scores


def witness(gene):
    for x, y in product(range(-10, 11), repeat=2):
        end = advance(gene, x, y)
        if end != (x, y):
            return [x, y, *end]


def theorem(gene, index):
    a, b, k = gene
    # Prove one coordinate at arbitrary n. Applying it at n+1 gives the other.
    lines = [f"""theorem cycle_{index} (f : Nat → Int) (n : Nat)
    (h : ∀ i, f (i+2) = (if 0 ≤ f (i+1) then ({a}) else ({b})) * f (i+1) - f i) :
    f (n+{k}) = f n := by"""]
    for j in range(k-1):
        y = f"f (n+{j+1})"
        lines.append(f"  have e{j} : f (n+{j+2}) = (if 0 ≤ {y} then ({a}) else ({b})) * {y} - f (n+{j}) := h (n+{j})")
    lines.append("  simp only [Nat.add_zero] at *")
    for j in range(k-1):
        lines.append(f"  all_goals split at e{j} <;> try omega")
    return "\n".join(lines)+f"\n#print axioms cycle_{index}\n"


def literature(out):
    query = "tropical cycles Lyness periodic recurrence"
    url = "https://api.crossref.org/works?" + urlencode(
        {"query.bibliographic": query, "rows": 6, "select": "title,DOI"})
    with urlopen(url, timeout=25) as response:
        items = json.load(response)["message"]["items"]
    links = [dict(title=i["title"][0], doi=i["DOI"]) for i in items if i.get("title")]
    (out/"references.json").write_text(json.dumps(dict(query=query, leads=links), indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--generations", type=int, default=40)
    parser.add_argument("--literature", action="store_true", help="Refresh Crossref leads")
    parser.add_argument("--audit", action="store_true", help="Check all bounded triples")
    args = parser.parse_args()
    if args.generations < 1:
        parser.error("generations must be positive")
    out = ROOT/"runs"/f"cycles_{args.seed}_{args.generations}"
    if args.audit:
        out = ROOT/"runs"/"audit"
    out.mkdir(exist_ok=True, parents=True)
    if args.audit:
        scores = {g: fitness(g) for g in product(range(-4, 5), range(-4, 5), range(2, 13))
                  if g[0] != g[1]}
        method = "Exhaustive enumeration covered all 792 triples in the specified bounds."
    else:
        scores = evolve(args.seed, args.generations)
        method = f"Seed {args.seed} produced {len(scores)} distinct candidates in {args.generations} generations."
    hits = []
    data = []
    for gene, score in sorted(scores.items()):
        example = witness(gene) if not score else next(
            [x, y, *advance(gene, x, y)] for x, y in TRAIN if advance(gene, x, y) != (x, y))
        data.append(dict(gene=gene, error=score, counterexample=example))
        if example is None:
            hits.append(gene)
    print(len(scores), hits, flush=True)
    (out/"search.json").write_text(json.dumps(data, indent=2))
    if args.literature:
        literature(out)
    source = out/"Cycles.lean"
    source.write_text("import Std\nset_option maxHeartbeats 8000000\n\n" +
                      "\n".join(theorem(g,i) for i,g in enumerate(hits,1)))
    report = out/"REPORT.md"
    report.write_text("# Unverified run\n")
    local = ROOT/"lean-4.14.0-linux/bin/lean"
    lean = str(local) if local.exists() else shutil.which("lean")
    if not lean or not hits:
        raise SystemExit("Missing Lean or no candidates")
    result = subprocess.run([lean, source.name], cwd=out, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out/"lean.log").write_text(result.stdout)
    if result.returncode or "sorry" in result.stdout:
        raise SystemExit("Verification failed. See lean.log")
    rows = [f"| cycle_{i} | {a} | {b} | {k} |" for i,(a,b,k) in enumerate(hits,1)]
    report.write_text(f"""# Periodic integer recurrences

For consecutive terms x and y, the next term is a·y − x when y ≥ 0 and b·y − x otherwise.
Lean verified that f(n+k) = f(n) for every natural index and arbitrary integer initial values.
The period k need not be minimal.

| Lean theorem | a | b | k |
|---|---:|---:|---:|
""" + "\n".join(rows) + f"""

{method}
We ranked by total absolute return error on five pairs, then challenged zero-error
candidates on all 441 integer pairs in [−10,10]². The search rejected {len(scores)-len(hits)}
with explicit witnesses. The proof splits on signs and uses integer arithmetic.
These results apply within the stated search bounds and establish no novelty.

The (1, −1) case is a [known period-nine example](https://ueaeprints.uea.ac.uk/id/eprint/38238/1/2012GriffithsJMSc.pdf#page=18).
Negating the sequence exchanges the two slopes. Bibliography matches require human review.
""")


if __name__ == "__main__":
    main()
