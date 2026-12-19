/-
**`existBefore.fresh.law`, linked** (#99 walx, 2026-12-19). Lean-first. A linking module (`*Linked`): the defs
module `ExistBeforeProofs.lean`'s `existBefore.fresh_law_of` at the WAL Link's `walfs.wal.wp_Exist`, as the server's
`Link.lean` passes it to `bootFsWalExist.wp_proof`. `existBefore.dir.law` is not proved here: see
`ExistBeforeProofs.lean`'s header.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ExistBeforeProofs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`existBefore.fresh.law`**: `wal.Exist(cfg.WALDir())` on a first start's `wal.bootRes cfg` answers `false` and
leaves it as it was. (The clock extension's instances: the WAL Link's, as the server Link's
`wp_bootFsWalExist` takes them.) -/
theorem existBefore.fresh_law_holds [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    existBefore.fresh.law (GF := GF) :=
  existBefore.fresh_law_of (_root_.Perennial.EtcdGrove.walfs.wal.wp_Exist walCodec walSrvMr)

end linked

end EtcdGrove
end Perennial

end
