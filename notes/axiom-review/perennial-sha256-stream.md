# Snapshot streaming on the translated SHA-256 implementation

[Perennial #794](https://github.com/mit-pdos/perennial/pull/794) merged as
`530e1727a`. Use the merged sources for review. This candidate leaves the
project pin unchanged. The separate deployment proposal uses ordinary
workload kind 24.

## What the contract assumes

The three aliases in `Proof/crypto/sha256/Streaming.lean` refer to translated
Go implementations of `crypto/sha256.New` and `Write` and `Sum` on
`*crypto/internal/fips140/sha256.Digest`. The generated method set excludes
`ReadFrom` and `SyscallConn`. The initializer proofs and the method table
establish dispatch. The behavior of the stream still relies on
`Sha256Stream.streaming`, including the return of the runtime indicator
calls under `RecordApproved`. Both uses of `Sum(nil)` prove the strict
input bound of 2^61 bytes from the bbolt map limit.

The existing initial environment allows the empty string or `"off"` for
`godebugFips140`. The crypto initializer proves that FIPS is disabled under
that condition. The client already includes reflection in its extension
list (`etcdNetExtsC_hasReflect`). The four generated SHA callers use the
same FIPS premise as the other crypto initializers. The handwritten
SwiftPaxos caller uses its existing premise too.

## Reproduce on the Lean builder

Use this branch with a checkout of Perennial containing the merged commit.
Set `PERENNIAL_REPO` to that checkout. The override affects only these
commands.

```bash
set -eu
private=$(mktemp -d "$PWD/.lake/sha-review.XXXXXXXX")
export private
mkdir "$private/perennial"
git -C "$PERENNIAL_REPO" archive 530e1727a8d2eed8c64324bfaf772488f0365340 | tar -x -C "$private/perennial"
export PERENNIAL_DIR="$private/perennial"
python3 etc/gen-init.py --check
python3 etc/gen-driver-boottable.py --check
python3 - <<'PY'
import json, os, pathlib
base = pathlib.Path(os.environ["private"])
manifest = json.loads(pathlib.Path("lake-manifest.json").read_text())
p = next(p for p in manifest["packages"] if p["name"] == "perennial")
manifest["packages"] = [dict(scope="", name="perennial", type="path",
    dir=str(base / "perennial"), inherited=False, configFile=p["configFile"],
    manifestFile=p["manifestFile"])]
(base / "override.json").write_text(json.dumps(manifest))
PY
rpc=Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc
dist=Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist
lake --packages="$private/override.json" build \
  +Perennial.Proof.crypto.sha256.StreamingTest +Proof.crypto.sha256.Streaming \
  +Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.InitLinked \
  +Proof.go_etcd_io.etcd.server.v3.auth.InitLinked \
  "+$rpc.InitLinked" "+$rpc.SnapshotHashLinked" "+$rpc.SnapshotServiceLinked" \
  "+$dist.backup.InitLinked" "+$dist.backup.PkgTable" \
  +SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.BootLinked
```
