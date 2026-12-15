"""Search for two-term integer recurrences at fixed strides."""
import argparse
import json
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REFERENCE = "https://www.fq.math.ca/Scanned/29-2/klein.pdf#page=3"


def sequence(p, q, size, x=0, y=1):
    for _ in range(size):
        yield x
        x, y = y, p*y + q*x


def search(p, q, k, bound, trials):
    f = list(sequence(p, q, trials + 2*k))
    for a in range(-bound, bound+1):
        for b in range(-bound, bound+1):
            # Train on n=0 only. Reserve all subsequent indices for falsification.
            if f[2*k] != a*f[k] + b*f[0]:
                continue
            row = dict(k=k, a=a, b=b)
            for n in range(1, trials):
                rhs = a*f[n+k] + b*f[n]
                if f[n+2*k] != rhs:
                    row["counterexample"] = dict(n=n, lhs=f[n+2*k], rhs=rhs)
                    break
            yield row


def proof(p, q, i, row):
    k, a, b = (row[key] for key in ("k", "a", "b"))
    steps = "\n".join(f"  have e{j} : f (n + {j+2}) = ({p}) * f (n + {j+1}) + ({q}) * f (n + {j}) := h (n + {j})" for j in range(2*k-1))
    return f"""
theorem stride_{i} (f : Nat → Int)
    (h : ∀ t, f (t + 2) = ({p}) * f (t + 1) + ({q}) * f t) (n : Nat) :
    f (n + {2*k}) = ({a}) * f (n + {k}) + ({b}) * f n := by
{steps}
  simp only [Nat.add_zero] at *
  omega
#print axioms stride_{i}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name, default in dict(p=1, q=1, strides=8, bound=50, trials=100).items():
        parser.add_argument("--"+name, type=int, default=default)
    args = parser.parse_args()
    if args.strides < 1 or args.bound < 0 or args.trials < 2:
        parser.error("Require strides >= 1, bound >= 0 and trials >= 2")
    rows = [r for k in range(1, args.strides+1)
            for r in search(args.p, args.q, k, args.bound, args.trials)]
    hits = [r for r in rows if "counterexample" not in r]
    out = ROOT / "runs" / "_".join(map(str, vars(args).values()))
    out.mkdir(parents=True, exist_ok=True)
    source = out / "Proofs.lean"
    source.write_text("import Std\n" + "".join(
        proof(args.p, args.q, i, r) for i, r in enumerate(hits, 1)))
    local = ROOT / "lean-4.14.0-linux/bin/lean"
    lean = str(local) if local.exists() else shutil.which("lean")
    status = "unverified"
    log = "Lean unavailable or no surviving candidates"
    if lean and hits:
        result = subprocess.run([lean, str(source)], stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        log = result.stdout
        status = "verified" if result.returncode == 0 else "failed"
    (out / "lean.log").write_text(log)
    for r in hits:
        k = r["k"]
        known = (args.p, args.q) == (1, 1) and r["b"] == (-1)**(k+1) and (
            r["a"] == list(sequence(1, 1, k+1, 2, 1))[-1])
        r["literature"] = REFERENCE if known else "unchecked"
        print(r)
    (out / "results.json").write_text(json.dumps(dict(
        parameters=vars(args), proof_batch=status, candidates=rows), indent=2))
    print(len(rows), "hypotheses,", len(hits), "survivors, Lean:", status, out)
    if status != "verified":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
