'''Rebuild the modular project with Lake and check its named theorem inventory.'''
from pathlib import Path
import hashlib, json, os, re, subprocess

root = Path(__file__).resolve().parent
os.chdir(root)
report = Path("verification")
report.mkdir(exist_ok=True)
sources = sorted(Path("SuperabundantBounds").glob("*.lean"))
vendor = sorted(Path("PrimeNumberTheoremAnd").rglob("*.lean"))
names = []
for path in sources + vendor:
    text = path.read_text()
    # Lean block comments can be nested, including in documentation examples.
    code = text
    while True:
        cleaned = re.sub(r"/-(?:(?!/-|-/).)*-/", " ", code, flags=re.S)
        if cleaned == code:
            break
        code = cleaned
    code = re.sub(r"--[^\n]*", "", code)
    if re.search(r"\b(sorry|admit|native_decide|axiom)\b", code):
        raise ValueError(path)
    if path in sources:
        names.extend("SuperabundantBounds."+name for name in
                     re.findall(r"^theorem\s+([^\s{(:]+)", code, re.M))
if len(names)!=len(set(names)) or len(names)<3158:
    raise RuntimeError("Unexpected theorem inventory")
targets = names + ["chebyshev_asymptotic","pi_alt'","MediumPNT"]
Path("Audit.lean").write_text("import SuperabundantBounds\nset_option maxRecDepth 1000000\n"+
    "".join("#print axioms "+n+"\n" for n in targets))
def audit(cmd):
    result = subprocess.run(cmd, text=True, capture_output=True)
    out = result.stdout+result.stderr
    (report/"axioms.txt").write_text(out)
    if result.returncode:
        raise RuntimeError(out[:1200])
    lines = re.findall(r"'([^\n]+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out)
    if [n for n,_ in lines]!=targets:
        raise RuntimeError("Incomplete audit: "+str(len(lines))+" records")
    ax = sorted({a.strip() for _,s in lines for a in s.split(",") if a.strip()})
    if not set(ax) <= {"propext","Classical.choice","Quot.sound"}:
        raise RuntimeError(ax)
    files = sources+vendor+[Path(n) for n in ("SuperabundantBounds.lean","Audit.lean","Statements.lean",
        "lake-manifest.json","lakefile.toml","lean-toolchain","verify_project.py")]
    hashes={str(f):hashlib.sha256(f.read_bytes()).hexdigest() for f in files}
    data=dict(project_theorems=len(names),project_modules=len(sources),vendor_modules=len(vendor),
        extra_pnt_checks=3,axioms=ax,remaining_input_for_unrestricted_M=None,verified_uniform_estimate="aeExponents_verified",
        unconditional_limits=["leastL_limit", "bounded_limit", "bounded_general", "units_verified", "growing_limit", "growing_general", "large_exponent_small", "two_limit", "theorem51_verified","corollary52_verified","logarithms_verified","max_limit_verified"],
        lean=Path("lean-toolchain").read_text().strip(),source_sha256=hashes)
    (report/"summary.json").write_text(json.dumps(data,indent=2)+"\n")
    print(len(names),ax)
if __name__=="__main__":
    subprocess.run(["lake","build","SuperabundantBounds"],check=True)
    audit(["lake","env","lean","Audit.lean"])
    with (report/"statements.txt").open("w") as out:
        subprocess.run(["lake","env","lean","Statements.lean"],stdout=out,check=True)
