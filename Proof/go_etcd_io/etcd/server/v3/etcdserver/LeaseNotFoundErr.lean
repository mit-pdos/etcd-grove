/-
**The errors that are not `lease.ErrLeaseNotFound`** (`errNotLeaseNotFound`, `LeaseRead.lean`): the `etcdserver/errors`
package's variables, `errors.New` errors with other messages. For `leaseTimeToLive` and its callees (2026-12-28).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCheckLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Init

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **An `etcdserver/errors` variable holds an error other than `lease.ErrLeaseNotFound`**. -/
theorem errorsVar_notLeaseNotFound [_root_.Perennial.errors.Assumptions] (X m : GoString) (e : GoInterfaceOk)
    (h : (X, m) ∈ go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs) (hm : m ≠ go!"lease not found") :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease -∗
      globalAddr X ↦□ GoInterface.ok e -∗ errNotLeaseNotFound (GoInterface.ok e) := by
  iintro #Herr #Hlp #He
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Herr
  icases Hei with ⟨-, #Hev, #HEC⟩
  ihave #N := EtcdGrove.errorsNewVars_mem h $$ Hev
  ihave #C := EtcdGrove.errVarCells_mem h $$ HEC
  ihave #L := EtcdGrove.errVarLeaf_of_newVar _ _ $$ N
  iunfold errVarLeaf at L
  icases L with ⟨%e', #He', %Hl, -⟩
  icombine He He' gives %h1
  cases h1
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hlp
  icases Hli with ⟨-, -, -, -, -, -, -, #CLNF, -⟩
  ihave #Hap := EtcdGrove.errVarApart_of X go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound m
    go!"lease not found" hm $$ C CLNF
  iunfold errVarApart at Hap
  icases Hap with ⟨%e1, %e2, #H1, #H2, %Hne⟩
  icombine He H1 gives %h1
  cases h1
  iunfold errNotLeaseNotFound
  iintro !> %e3 #He3 Hi
  icombine H2 He3 gives %h2
  cases h2
  iapply errIsTrue_leaf_ne e _ Hl Hne $$ Hi

/-- `errNotLeaseNotFound` as the lease reads' not-found clause takes it: anything follows. -/
theorem errNotLeaseNotFound_absurd (err : GoInterface) (P : IProp GF) :
    errNotLeaseNotFound err ⊢
      □ (∀ e : GoInterfaceOk,
        globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□ GoInterface.ok e -∗
        errIsTrue err (GoInterface.ok e) -∗ P) := by
  iunfold errNotLeaseNotFound
  iintro #H !> %e #He Hi
  iexfalso
  iapply H $$ He Hi

end proof

end EtcdGrove
end Perennial
