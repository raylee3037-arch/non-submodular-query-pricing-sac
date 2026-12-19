"""Build with Lean and the local mathlib cache, without modifying the cache."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
OUT = ROOT / ".build"
PACKAGES = Path(os.getenv("ORGANIZATION_PACKAGES", ".lake/packages"))
MODULES = [
    "Marginal", "ClassicalPrices", "GateBounds", "Experiments", "FromGates",
    "Sectors", "Chains", "Ports", "Return", "Copies", "Combined", "Contacts",
    "SingleGate", "Arc", "Reference", "Transfer", "Mesh", "Sweep", "Endpoint",
    "Critical", "Route", "Physical", "Diagonal", "Bridge", "CostCeiling",
    "Power", "Slope", "ChainPower", "TwoSided", "Scale", "Guarded", "Estimate",
    "AC3Interval", "LimitPlan", "LimitPrice", "Slice", "Ray", "EdgeRates",
    "Boundary", "Sharpened", "Mirror", "Angles", "Payments",
    "AtCut", "Width", "OneInterval", "Results",
    "PartialBill", "FiniteEntropy", "EntropyProduct", "RankCover",
    "ExactDistance", "PortDistance", "CountableEntropy", "Distance",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    args = sys.argv[1:]
    resume = args == ["--resume"]
    if resume:
        args = []
    if any(m not in MODULES for m in args):
        raise SystemExit("Use python check.py or supply module names: " + " ".join(MODULES))
    OUT.mkdir(exist_ok=True)
    libs = sorted(p for p in PACKAGES.glob("*/.lake/build/lib/lean") if p.is_dir())
    if not any((p / "Mathlib").is_dir() for p in libs):
        raise SystemExit(f"Set ORGANIZATION_PACKAGES to the compiled packages directory. Missing: {PACKAGES}")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [OUT, *libs])))
    lean = (subprocess.check_output(["elan", "which", "lean"], cwd=ROOT, text=True).strip()
            if shutil.which("elan") else "lean")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    if (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1] not in version:
        raise SystemExit("Unexpected Lean version: " + version)
    print(version, flush=True)
    log = [version, f"mathlib: {PACKAGES / 'mathlib'}"]
    head = PACKAGES / "mathlib/.git/HEAD"
    if head.is_file():
        log.append("mathlib HEAD: " + head.read_text().strip())
    if not args and {p.stem for p in ROOT.glob("*.lean")} != set(MODULES):
        raise SystemExit("Module list does not match the Lean sources in this directory.")
    report = ROOT / "verification.txt"
    reuse = (resume and report.exists() and
             report.read_text(encoding="utf-8").splitlines()[:len(log)] == log)
    previous_finish = 0
    names = []
    for m in args or MODULES:
        source = (ROOT / f"{m}.lean").read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern)\b", source):
            raise SystemExit("Unexpected proof escape in " + m)
        local = ["Rise." + n for n in re.findall(
            r"^(?:@\[.*?\]\s*)?(?:theorem|lemma)\s+([^\s(:]+)", source, re.M)]
        if not local:
            raise SystemExit("No theorems in " + m)
        # Only --resume may reuse a consecutive, text-identical prefix
        # of one ordered build. A stale or missing input rebuilds the entire tail.
        checked = source + "\n" + "".join(f"#print axioms {n}\n" for n in local)
        src, binary, record = (OUT / f"{m}.{suffix}" for suffix in ("lean", "olean", "log"))
        reuse = (reuse and all(p.is_file() for p in (src, binary, record))
                 and previous_finish <= src.stat().st_mtime_ns
                 <= binary.stat().st_mtime_ns <= record.stat().st_mtime_ns
                 and src.read_text(encoding="utf-8") == checked)
        if reuse:
            output = record.read_text(encoding="utf-8")
            previous_finish = record.stat().st_mtime_ns
            code = 0
            print(f"Reading checked prefix: {m} ({len(local)})", flush=True)
        else:
            print(f"Checking {m} ({len(local)})", flush=True)
            src.write_text(checked, encoding="utf-8")
            proc = subprocess.run([lean, "-j2", "-DwarningAsError=true", "-o", binary.name, src.name],
                                  cwd=OUT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  encoding="utf-8", errors="replace", timeout=240)
            output, code = proc.stdout, proc.returncode
            record.write_text(output, encoding="utf-8")
        if code or re.search(r"\b(?:warning|error)(?:\([^)]+\))?:|sorryAx", output):
            print(output, flush=True)
            raise SystemExit(code or 1)
        deps = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output))
        deps.update({n: "" for n in re.findall(r"'([^']+)' does not depend on any axioms", output)})
        for n in local:
            if n not in deps or set(re.findall(r"[\w.]+", deps[n])) - ALLOWED:
                raise SystemExit(f"Check dependencies of {n}: {deps.get(n)}")
        names.extend(local)
        log.extend([f"\n{m}.lean", output.strip()])
    result = f"PASS: {len(names)} declarations across {len(args or MODULES)} modules."
    print(result)
    if not args:
        report.write_text("\n".join([*log, "", result, ""]), encoding="utf-8")


if __name__ == "__main__":
    main()
