#!/bin/sh
set -eu
lab=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
topic=$(CDPATH= cd -- "$lab/../.." && pwd)
packages=${L4H_LEAN_PACKAGES:-"$topic/lean/environment/.lake/packages"}
workspace=$(mktemp -d)
trap 'rm -rf -- "$workspace"' 0
paths=$(python3 - "$topic/lean/environment/lake-manifest.json" "$packages" <<'PYTHON'
import json
import pathlib
import subprocess
import sys

manifest = json.loads(pathlib.Path(sys.argv[1]).read_text())
packages = pathlib.Path(sys.argv[2]).resolve()
paths = []
for package in manifest["packages"]:
    repository = packages / package["name"]
    head = subprocess.check_output(
        ["git", "-C", str(repository), "rev-parse", "HEAD"], text=True
    ).strip()
    if head != package["rev"]:
        raise SystemExit(f"Wrong revision: {package['name']}: {head}")
    subprocess.run(["git", "-C", str(repository), "diff", "--quiet", "HEAD", "--"], check=True)
    library = repository / ".lake/build/lib/lean"
    if library.is_dir():
        paths.append(str(library))
print(":".join(paths))
PYTHON
)
cp "$topic/lean/targets/proposition/Target.lean" "$workspace/Target.lean"
cp "$lab/Extension.lean" "$lab/Obstruction.lean" "$workspace/"
export LEAN_PATH="$workspace:$paths"
cd "$workspace"
elan run leanprover/lean4:v4.35.0 lean -o Target.olean Target.lean
elan run leanprover/lean4:v4.35.0 lean -o Extension.olean Extension.lean
elan run leanprover/lean4:v4.35.0 lean Obstruction.lean
