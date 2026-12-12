/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/walpb/Snapshot__PbModelReset.lean`: the store of the
zero struct.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelReset

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

set_option goose.wp.extras true

theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelReset.wp_proof :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelReset.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start as Hl
  iunfold snapStructAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
