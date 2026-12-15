/- A crash writer records which tracked-bucket predicate MVCC registered
when opening the backend. Ordinary callers use the untracked alternative. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.PrStamp

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]

/-- Kept at the installed lessor site. The registration and backend both
name the batch predicate that a successful revoke must update. -/
def srvRevokeReg (E : apply.AEnv GF) (d : mvcc.KBReal) : IProp GF :=
  iprop(⌜E.PrB = fun _ _ => iprop(True)⌝ ∨
    (mvcc.prStamp d.gx (E.PrB d) ∗
      backend.isBackend d.γB d.P (mvcc.api.mvccW d.gx) (E.Pk d) d.be (E.PrB d) ∗
      ⌜mvcc.bridgeParams d.P⌝))

instance srvRevokeReg_persistent (E : apply.AEnv GF) (d : mvcc.KBReal) :
    Persistent (srvRevokeReg E d) := by
  unfold srvRevokeReg; infer_instance

theorem srvRevokeReg_plain (E : apply.AEnv GF) (d : mvcc.KBReal)
    (h : E.PrB = fun _ _ => iprop(True)) : ⊢ srvRevokeReg E d := by
  unfold srvRevokeReg
  iintro; ileft; ipureintro; exact h

end Perennial.EtcdGrove
