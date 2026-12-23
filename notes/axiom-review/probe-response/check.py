"""On the VM, run from the repo root after the etcd translation."""
from dataclasses import replace
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, "etc")
import goose

here = Path(__file__).resolve().parent
src = Path(".lake/goose/etcd.proph").resolve()
os.environ["GOTOOLCHAIN"] = "go1.27.3"
with tempfile.TemporaryDirectory(dir=Path(".lake").resolve()) as tmp:
    zone = Path(tmp) / "zone"
    zone.write_text("Zone Test/Offset 24:00 - MAX\n")
    subprocess.run(["zic", "-d", tmp, zone], check=True)
    test = ["go", "test", "-v", "-count=1"]
    for tz in ("UTC", str(Path(tmp) / "Test/Offset")):
        subprocess.run([*test, here / "probe_test.go"], check=True,
                       cwd=".lake/goose/etcd/server", env=dict(os.environ, TZ=tz))

    # Compare the generated methods to the real encoding/json. Only the
    # temporary module copy gets the model files, never the module cache.
    proj = next(p for p in goose.PROJECTS if p.name == "etcd")
    root = "github.com/xiang90/probing.Health"
    assert root in proj.jsonmodel_roots
    proj = replace(proj, jsonmodel_roots=[root], module_models=None)
    env = goose.module_models_env(proj, str(src), None, tmp)
    generated = goose.jsonmodel_entries(proj, str(src), env, tmp)
    for target, model in generated.items():
        if not Path(target).resolve().is_relative_to(Path(tmp) / "modcopy"):
            raise ValueError(target)
        shutil.copyfile(model, target)
    check = Path(tmp) / "codec_test.go"
    shutil.copyfile(here / "codec_test.go.in", check)
    subprocess.run([*test, "-tags", "netmodel", check],
                   cwd=src / "server", env=dict(env, TZ="UTC"), check=True)
