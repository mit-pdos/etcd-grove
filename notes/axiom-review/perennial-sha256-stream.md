# Proposed Go table bindings for snapshot streaming

The [Perennial patch](perennial-sha256-stream.patch) applies to both this
checkout's pin `6f0616c0bd7d` and Perennial `lean` at `256d535ba44c`. This is
a review candidate. An ordinary build still needs the Perennial change to
land and the pin to advance.

## Ownership and trust

Go's non-BoringCrypto `crypto/sha256.New` returns a pointer to
`crypto/internal/fips140/sha256.Digest`. The proposal pins `New` in its
public package and `Write` and `Sum` in the receiver's package. The package
configs mark all three bodies opaque. The generated assumptions bind each
table entry to the corresponding `.impl`. The generated method set includes
neither `ReadFrom` nor `SyscallConn`. The package's existing initializer
is unchanged, and no behavioral axiom is added to Perennial.

The deployment requires only the backup and internal digest packages
when backup is enabled. The backup package imports public `crypto/sha256`.
`Sha256Stream.streaming` uses aliases for the same three bodies. It
remains a behavioral assumption about them. Both `Sum(nil)` callers use the
bbolt map limit to show that the input has fewer than 2^61 bytes. Review the
changed closure of all users of public `crypto.sha256.Assumptions` after
updating the pin.

## Reproduce in an isolated checkout

Start from this branch in a worktree with the unmodified pinned dependencies.
Run the following on the Lean builder, using a fresh directory for the copy.
Only the private copy of Perennial is patched. The path override leaves
`lake-manifest.json` unchanged.

```bash
set -eu
private=$(mktemp -d "$PWD/.lake/sha-review.XXXXXXXX")
export private
mkdir "$private/perennial"
rsync -a --exclude=.lake/ .lake/packages/perennial/ "$private/perennial/"
git -C "$private/perennial" apply "$PWD/notes/axiom-review/perennial-sha256-stream.patch"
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
dist=Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist
lake --packages="$private/override.json" build \
  Perennial.Proof.crypto.sha256.StreamingTest \
  Proof.crypto.sha256.Streaming \
  "$dist.TopLevelRobustness" "$dist.TopLevelWitness"
```

`StreamingTest` checks all three table instances and proves both excluded
interfaces from the generated method set. The patch includes the two
Goose configs, generated code, proof scaffolding and generation list.
