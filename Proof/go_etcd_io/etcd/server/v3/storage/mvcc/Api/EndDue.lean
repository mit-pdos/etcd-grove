/- A lease delete keeps the lock token pending until the transaction's
commit callback returns the new tracked image. Each ordinary contract
is the case D = none. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.WsTxnSteps

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

abbrev mvcc.storeTxnWrite.Changes.specDue (D : Option (IProp GF)) : Prop :=
  ∀ (trace : Loc) (tw s : Loc) (γ : mvcc.StoreNames) (ilog : mvcc.Log) (pend : List mvcc.Change)
    (crev : Int) (Z : IProp GF) (ld : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗ mvcc.storeTxnWriteIsDue D tw s γ trace ilog pend crev Z ld }}
    (App (Val (tw @!! go.GoType.PointerType storeTxnWrite.ty @!! go!"Changes")) (Val #()))
  {{ (chs : GoSlice) (ps : List Loc), RET #chs;
      chs ↦* ps ∗ mvcc.changesAre ps ilog pend ∗ ⌜ps.length = pend.length⌝ ∗
      mvcc.storeTxnWriteCoreDue D tw s γ trace ilog pend chs ps false crev Z ld }}

abbrev mvcc.storeTxnWrite.Rev.specDue (D : Option (IProp GF)) : Prop :=
  ∀ (trace : Loc) (tw s : Loc) (γ : mvcc.StoreNames) (ilog : mvcc.Log) (pend : List mvcc.Change)
    (chs : GoSlice) (ps : List Loc) (sealed : Bool) (crev : Int) (Z : IProp GF)
    (ld : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.storeTxnWriteCoreDue D tw s γ trace ilog pend chs ps sealed crev Z ld }}
    (App (Val (tw @!! go.GoType.PointerType storeTxnWrite.ty @!! go!"Rev")) (Val #()))
  {{ RET #(W64 ((ilog.length : Int) - 1) : w64);
      mvcc.storeTxnWriteCoreDue D tw s γ trace ilog pend chs ps sealed crev Z ld }}

abbrev mvcc.storeTxnWrite.End.specDue (D : Option (IProp GF)) : Prop :=
  ∀ (trace : Loc) (tw s : Loc) (γ : mvcc.StoreNames) (ilog : mvcc.Log) (pend : List mvcc.Change)
    (chs : GoSlice) (ps : List Loc) (sealed : Bool) (P : IProp GF) (crev : Int)
    (Z : IProp GF) (ld : Bool) (Y G R Zu : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.storeTxnWriteCoreYDue D tw s γ trace ilog pend chs ps sealed crev Z ld Y ∗ mvcc.hookP γ P ∗ (R -∗ |={⊤}=> mvcc.lockPaid D P ∗ Zu) ∗
      mvcc.certOkNext γ ilog pend ∗ mvcc.logQPre γ ilog pend ∗
      G ∗ □ (mvcc.slotF γ ∗ G -∗ False) ∗ mvcc.endCb γ ilog pend crev Y R }}
    (App (Val (tw @!! go.GoType.PointerType storeTxnWrite.ty @!! go!"End")) (Val #()))
  {{ RET #(); mvcc.storeReaderC s γ ∗ □ Z ∗ mvcc.idxCert γ.idx (mvcc.commitLog ilog pend) ∗
      mvcc.logQPost γ ilog pend ∗ G ∗ Zu }}

abbrev mvcc.metricsTxnWrite.Changes.specDue (D : Option (IProp GF)) : Prop :=
  ∀ (trace : Loc) (mw s : Loc) (γ : mvcc.StoreNames) (ilog : mvcc.Log) (pend : List mvcc.Change)
    (puts deletes putSize : w64) (crev : Int) (Z : IProp GF) (ld : Bool) (Tr : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isTxnWriteTDue D mw s γ trace ilog pend puts deletes putSize crev Z ld Tr }}
    (App (Val (mw @!! go.GoType.PointerType metricsTxnWrite.ty @!! go!"Changes")) (Val #()))
  {{ (chs : GoSlice) (ps : List Loc), RET #chs;
      chs ↦* ps ∗ mvcc.changesAre ps ilog pend ∗ ⌜ps.length = pend.length⌝ ∗
      mvcc.isTxnWriteCoreYDue D mw s γ trace ilog pend puts deletes putSize chs ps false crev Z ld
        (mvcc.slotY γ ilog) Tr }}

abbrev mvcc.metricsTxnWrite.End.specDue (D : Option (IProp GF)) : Prop :=
  ∀ (trace : Loc) (mw s : Loc) (γ : mvcc.StoreNames) (kind : mvcc.TxnKind) (crev : Int)
    (Z Y G R Tr Zu : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isTxnEndYDue D mw s γ trace kind crev Z Y Tr ∗
      mvcc.txnEndPreHDue D γ kind R Zu ∗ mvcc.txnEndX γ kind crev Y G R }}
    (App (Val (mw @!! go.GoType.PointerType metricsTxnWrite.ty @!! go!"End")) (Val #()))
  {{ RET #(); mvcc.storeReaderC s γ ∗ □ Z ∗ mvcc.txnEndPostH γ kind ∗
      Tr ∗ mvcc.txnEndXPost kind G Zu }}

abbrev mvcc.watchableStoreTxnWrite.End.specDue (D : Option (IProp GF)) : Prop :=
  ∀ (trace : Loc) (tw s st : Loc) (γ : mvcc.WsNames) (ilog : mvcc.Log) (pend : List mvcc.Change)
    (puts deletes putSize : w64) (P : IProp GF) (crev : Int) (ld : Bool) (G R Tr Zu : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isWatchTxnWriteTDue D tw s st γ trace ilog pend puts deletes putSize crev ld Tr ∗
      mvcc.hookP γ.st P ∗ (R -∗ |={⊤}=> mvcc.lockPaid D P ∗ Zu) ∗ mvcc.certOkNext γ.st ilog pend ∗
      G ∗ □ (mvcc.slotF γ.st ∗ G -∗ False) ∗ mvcc.wsEndCbY γ ilog pend crev R }}
    (App (Val (tw @!! go.GoType.PointerType watchableStoreTxnWrite.ty @!! go!"End")) (Val #()))
  {{ RET #(); mvcc.storeReaderC st γ.st ∗ mvcc.idxCert γ.st.idx (mvcc.commitLog ilog pend) ∗
      Tr ∗ G ∗ Zu }}

end proof

end EtcdGrove
end Perennial
