/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/walpb/Snapshot__PbModelIsInit.lean`: the method
returns the constant `true`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelIsInit

@[expose] public section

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

theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelIsInit.wp_proof :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelIsInit.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
