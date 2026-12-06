/-
**The server's off contracts at any off names** (#89 1d.2, B1 option (a), 2026-12-05): the off-mode
store is built at fresh names (`auth.AuthMode.offN γo`, its constructor's revision tie), while the
server's off mode is `auth.AuthMode.off` (`apply.AEnv.authOff`). The contracts the server takes of the
store use the mode only through its verdicts, `adminAdmitted` and `isOn`, whose off arms ignore the
names, so the constructor's contracts carry to `.off` unchanged.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Contracts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `isAuthStore` at an off mode is at every off mode's. -/
theorem apply.isAuthStore_offN [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
    (st : GoInterface) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc)
    (BT : mvcc.KBReal → IProp GF) (RD : IProp GF) (RW : IProp GF) (γo γo' : auth.OffNames) :
    apply.isAuthStore st Pk f BT RD (.offN γo) RW = apply.isAuthStore st Pk f BT RD (.offN γo') RW := rfl

/-- `isReqAuthBound` at an off mode is at every off mode's. -/
theorem isReqAuthBound_offN [raftAsm : go_etcd_io.raft.v3.Assumptions] (st : GoInterface)
    (RD : IProp GF) (γo γo' : auth.OffNames) :
    isReqAuthBound st RD (.offN γo) = isReqAuthBound st RD (.offN γo') := rfl

end defs

end EtcdGrove
end Perennial
