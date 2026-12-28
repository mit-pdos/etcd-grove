/-
**The snapshot directory's restart prefix of `bootstrapSnapshot` after a graceful stop, over the pinned directory**
(2026-12-28; until then a pending `?` law over the open handle `snapDirInvH`, F1 option 2, 2026-12-04, which nothing
could prove: the open marker was persistent, so nothing excluded a concurrent `SaveDBFrom`).

A graceful stop gives back every share of the open directory: the apply thread's (`ReleaseSnapDBs` runs only in apply
jobs, which `sched.Stop()` waits for) and the transport's (`SaveDBFrom` runs only in the snapshot handler, which
`Transport.Stop()` waits for), with the stop slot's tracked part (`snapDirAll`), and the defragmentation's temporary
names. The next incarnation's `bootstrapSnapshot` lends them (`snapDirReopen`) and pins the directory with them
(`snapDirReopen_pinF`): `snapDirPinG`. Over it the two calls of the prefix hold as over a crash image's
(`bootstrapSnapDirClean.spec`, whose header says why each is true of the Go code), and its end opens the directory
again and gives every share and the names back (`snapDirPinG_openF`). Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.fileutil
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Spec.go_uber_org.zap.Defs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapDirClean
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRepin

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

/-- See the file header: the two triples of `bootstrapSnapDirClean.specAt` over the directory pinned from its shares,
with the snapshot directory's length bound (`bootstrapSnapDirClean.spec`'s). -/
abbrev bootstrapSnapDirCleanOpen.spec : Prop :=
  bootstrapSnapDirClean.specAt (GF := GF) (hG := hG)
    (fun sd γd img Rm => iprop(snapSteps.snapDirPinG sd γd img Rm ∗ ⌜sd.length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax⌝))

end spec

end EtcdGrove
end Perennial
