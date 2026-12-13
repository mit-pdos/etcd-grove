/- Lean-first (no Rocq counterpart).
# The server's hook certificate (I-L step 5, 2026-12-12)

The backend's hooks' contract (`backend.hooksSpec`) returns a persistent certificate `Hk S` of the data `S` the hook
leaves, which the commit point hands to the certificate law (`backend.kbIcLaw … Hk`). The server's is I-L's
certificate `ilCert` (`etcdserver/CommitSaveL.lean`) at the view `rbData P S` and the stored index `metaIdxOf S` of
that data. Defined here because `metaIdxOf` is this layer's (`BackendKeep.lean`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CommitSaveL

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-L, step 5) **The server's hook certificate** (`backend.hooksSpec`'s `Hk`): I-L's certificate `ilCert` of the
data `S` the hook leaves, at its view `rbData P S` and its stored index `metaIdxOf S`. -/
def srvHk (γr : ReadNames) (k0 n0 : Nat) (P : backend.BParams) (S : backend.Data) : IProp GF :=
  ilCert γr k0 n0 (backend.rbData P S) (bkImage.metaIdxOf S)

instance srvHk_persistent (γr : ReadNames) (k0 n0 : Nat) (P : backend.BParams) (S : backend.Data) :
    Persistent (srvHk (GF := GF) γr k0 n0 P S) := by
  unfold srvHk; infer_instance

end defs

end EtcdGrove
end Perennial
