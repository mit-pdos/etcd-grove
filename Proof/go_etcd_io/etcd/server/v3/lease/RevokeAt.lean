/- The lessor's commit callback can update a view-indexed batch predicate. -/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LeaseDomain
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Revoke

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI mvcc.api

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.lease.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The lessor passes the caller's closing resource from the commit to End.
A missing lease leaves the original cell and hook precondition untouched. -/
abbrev lease.lessor.Revoke.specAt (Own : mvcc.KBReal → IProp GF → backend.Data → IProp GF)
    (Close : GoString → IProp GF → IProp GF → IProp GF) (D : Option (IProp GF) := none) : Prop :=
  ∀ (lp : Loc) (γ : MvccName) (id : w64) (rd : GoFunc) (q : Qp) (B : mvcc.KBReal) (P : IProp GF)
    (f : GoFunc) (σ₀ : MvccState) (L : List w64) (r : GMap GoString backend.BktData)
    (Pre Q Y : IProp GF) (w : Option lease.LWin),
  let γl := mvccLeases γ
  let dels := mvcc.leaseDels (mvcc.stateAfter σ₀.log) id
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      lease.lessorInv lp γl ∗ lease.lessorRevocable γl ∗ mvccReaders γ 1 ∗
      lease.rdOwn γl rd ∗ mvccDeleter rd γ ∗
      mvccBackend γ q B P ∗ hookIs B f ∗ Pre ∗ mvcc.api.hookRun P f Pre Q (mvcc.api.storageBL B) ∗
      ⌜σ₀.pending = none ∧ (mvcc.stateAfter σ₀.log).length ≤ 2 ^ 62 ∧
        MvccReachable σ₀ ∧ σ₀.log.length + 3 ≤ 2 ^ 63⌝ ∗
      (if decide (id ∈ L) then
        srvApi.auBegin γ σ₀ iprop(lease.winWit γl w (mvcc.leaseItemsOf (mvcc.stateAfter (mvcc.commitLog σ₀.log dels))) -∗
          Q -∗ srvApi.auEnd γ σ₀ dels (Close (u64Le id).reverse P Y))
       else iprop(True)) ∗
      lease.leaseOwnW γl L (mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log)) w ∗ lease.domainIn D γl L (L.filter (· != id)) (id ∈ L) ∗
      Own B P r ∗ ⌜mvcc.leaseParams B.P⌝ ∗ lease.lessorBeOn lp B.be ∗
      ⌜lease.winDrops w (mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log))
        (fun it => (mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log)).lookup it = some id)⌝ }}
    (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty
      @!! go!"Revoke")) (Val #id))
  {{ (err : GoInterface), RET #err; mvccReaders γ 1 ∗ lease.rdOwn γl rd ∗
      mvccBackend γ q B P ∗
      lease.lessorBeOn lp B.be ∗
      ((⌜id ∉ L⌝ ∗
          (∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□
            GoInterface.ok e ∗ ⌜err = GoInterface.ok e⌝) ∗
          Pre ∗
          lease.leaseOwnW γl L (mvcc.leaseItemsOf (mvcc.stateAfter σ₀.log)) w ∗ lease.domainOut D γl L ∗
          Own B P r) ∨
       (⌜id ∈ L ∧ err = GoInterface.nil⌝ ∗ Y ∗
          lease.leaseOwnW γl (L.filter (· != id))
            (mvcc.leaseItemsOf (mvcc.stateAfter (mvcc.commitLog σ₀.log dels))) w ∗
          lease.domainOut D γl (L.filter (· != id)) ∗
          Own B P
            (mvcc.rbDel r mvcc.leaseName (u64Le id).reverse))) }}

end Perennial.EtcdGrove
