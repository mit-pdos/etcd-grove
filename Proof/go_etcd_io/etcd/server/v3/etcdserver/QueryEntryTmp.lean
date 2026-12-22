module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.QueryEntryOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section tmp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- TEMPORARY (never lands): P2's linked proof replaces it. -/
theorem queryEntryOn_linked : queryEntryOn.spec (GF := GF) (hG := hG) := sorry

end tmp
end EtcdGrove
end Perennial
