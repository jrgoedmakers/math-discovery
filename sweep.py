"""Run one new evolutionary search per hour until interrupted."""
import subprocess
import sys
import time
from cycles import ROOT

if __name__ == "__main__":
    seed = 43
    while True:
        while (ROOT/"runs"/f"cycles_{seed}_40").exists():
            seed += 1
        subprocess.run([sys.executable, str(ROOT/"cycles.py"), "--seed", str(seed)], check=True)
        time.sleep(3600)
