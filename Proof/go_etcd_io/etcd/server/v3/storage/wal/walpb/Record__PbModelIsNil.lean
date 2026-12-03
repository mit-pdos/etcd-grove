/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/walpb/Record__PbModelIsNil.lean`: the method
compares the receiver with `nil`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__PbModelIsNil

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

theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelIsNil.wp_proof :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelIsNil.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
