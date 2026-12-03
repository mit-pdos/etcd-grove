/-
**`fileutil.RemoveMatchFile(lg, cfg.SnapDir(), p)` at a restart, over the snapshot directory's invariant**
(`bootstrapSnapshot`, `server/etcdserver/bootstrap.go:252-283` at the etcd fork's `d60ae0595`; bootstrap restart
S5, gap G3, 2026-12-03, a named `?` law by the coordinator's decision). With the snapshot directory `sd`'s
invariant (`snapDirInvH`, which a restart's image holds) and a match function `mf` deciding a pure predicate `p`
that rejects every name of `snap.snapDirNames` (`db` and every index's canonical `<16 hex>.snap.db`),
`RemoveMatchFile` returns some error (which `bootstrapSnapshot` only logs) and changes nothing the invariant's
holders see.

Why it is true of Go (`client/pkg/fileutil/fileutil.go:176-205`): `Exist(dir)` (`os.Stat`), `ReadDir(dir)`, then
for each name `mf` accepts `os.Remove(dir/name)`, collecting the failures. The three predicates `bootstrapSnapshot`
passes are `strings.HasPrefix(name, "tmp")`, `strings.HasPrefix(strings.ToLower(name), "db.tmp")` and
`strings.HasSuffix(strings.ToLower(name), ".snap")`: none accepts `db` or `<16 hex>.snap.db` (a hex digit first,
`.db` last), so every name removed is one the invariant's `snap.snapDirOwn` claims (`osNames J (.except
snapDirNames) (DFrac.own 1) h`, `h` free: the claim on every other name of the directory, held there for good so
that no one else creates a `tmp*` or non-canonical file there), and nothing the invariant's body (`snapDirBody`:
the canonical `.snap.db` files) or the backend's `fileHolds` (`db`) holds is touched. `os.Remove` (this
repository's model, `TrustedCode/os.lean`: `unlink(2)`, then `rmdir(2)` on failure, each retried on `EINTR`) of
such a name: a file is unlinked; a directory is removed if empty (else `ENOTEMPTY`, an error); a name gone
meanwhile fails with `ENOENT`. Each step is atomic on the claim inside the invariant.

Not proved: every `os.Remove` spec of the model (`Spec/os/Remove.lean`, `RemoveN.lean`) needs the caller to keep a
fraction of the name's claim across the call, while the invariant must hold the whole claim after every step.
**F1** discharges it: a shared-mode `os.Remove` spec with the claim entirely in the atomic update, for every
entry kind (proved in `Proof/os` over `UnlinkN`'s unlink and rmdir steps; sized 500-800 lines), then this law over
it (`ReadDir` at the claim `.only []` split off inside one opening, `osNames_split` at `[]`; the loop; the
closures; sized 300-400 lines). `?` in the server's link (`etc/link-lean-first-server.txt`). Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.fileutil
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev bootstrapSnapDirClean.spec : Prop :=
  ∀ (lg : Loc) (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : w64 → IProp GF) (mf : GoFunc) (p : GoString → Bool),
  (∀ b, b ∈ snap.snapDirNames → p b = false) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗
      snapDirInvH sd γd img Rm ∗
      □ (∀ s : GoString, {{ True }} (App (Val #mf) (Val #s)) {{ RET #(p s); True }}) }}
    (App (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.RemoveMatchFile)) (Val #lg))
      (Val #sd)) (Val #mf))
  {{ (err : GoInterface), RET #err; True }}

end spec

end EtcdGrove
end Perennial
