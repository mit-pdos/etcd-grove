/- Contracts for a pair of creation comparisons and one default Get. -/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.FenceHistory
public import Proof.go_etcd_io.etcd.client.v3.KVService
public import Proof.go_etcd_io.etcd.client.v3.InvTxnBuilder

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.api.v3

def fenceIf (k₁ k₂ : GoString) (c₁ c₂ : w64) : TxnBuild :=
  { TxnBuild.empty with
    model := { TxnModel.empty with cmps := [createGuard k₁ c₁, createGuard k₂ c₂] }, cif := true }

def fenceBuild (k₁ k₂ : GoString) (c₁ c₂ : w64) : TxnBuild :=
  { model := fenceTxn k₁ k₂ c₁ c₂, cif := true, cthen := true, celse := false }

section client
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

abbrev fenceIface (tp : Loc) : GoInterfaceOk :=
  interface.mk (go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty) #tp

abbrev fenceIfLaw : Prop :=
  ∀ (tp : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (sl : GoSlice)
    (a b : go_etcd_io.etcd.client.v3.Cmp) (k₁ k₂ : GoString) (c₁ c₂ : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
        txnObjAt tp addr ci cd TxnBuild.empty ∗ sl ↦*□ [a, b] ∗
        cmpAt a (createGuard k₁ c₁) ∗ cmpAt b (createGuard k₂ c₂) }}
      (App (Val #(methods (fenceIface tp).ty go!"If" (fenceIface tp).v)) (Val #sl))
    {{ RET #(GoInterface.ok (fenceIface tp)); txnObjAt tp addr ci cd (fenceIf k₁ k₂ c₁ c₂) }}

abbrev fenceThenLaw : Prop :=
  ∀ (tp : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (sl : GoSlice)
    (o : go_etcd_io.etcd.client.v3.Op) (k₁ k₂ : GoString) (c₁ c₂ : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
        txnObjAt tp addr ci cd (fenceIf k₁ k₂ c₁ c₂) ∗ sl ↦*□ [o] ∗ opFullAt o (keyOp k₂) }}
      (App (Val #(methods (fenceIface tp).ty go!"Then" (fenceIface tp).v)) (Val #sl))
    {{ RET #(GoInterface.ok (fenceIface tp)); txnObjAt tp addr ci cd (fenceBuild k₁ k₂ c₁ c₂) }}

abbrev fenceCommitLaw : Prop :=
  ∀ (api tp : Loc) (addr : List GoString)
    (γ : KMNames) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (P : GoString → Prop) (hW : γ.W = onePutLog P)
    (pfx k₁ k₂ : GoString) (id₁ id₂ c₁ c₂ R₁ R₂ : w64)
    (t₁ t₂ : Loc) (b₁ b₂ : Bool) (hid : id₁ ≠ id₂)
    (hp : ∀ k, pfx <+: k → P k) (hlen : pfx.length + 17 ≤ 2 ^ 28),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
        txnObjAt tp addr ci cd (fenceBuild k₁ k₂ c₁ c₂) ∗
        txnKvIs tp api ∗ isKv api γ.kv false ∗ kmInv γ ∗
        (fenceAt (EM := etcdModelOfKV γ) pfx c₁ R₁ ∗
          acquisition (EM := etcdModelOfKV γ) pfx k₁ id₁ c₁ t₁ b₁) ∗
        (fenceAt (EM := etcdModelOfKV γ) pfx c₂ R₂ ∗
          acquisition (EM := etcdModelOfKV γ) pfx k₂ id₂ c₂ t₂ b₂) }}
      (App (Val #(methods (fenceIface tp).ty go!"Commit" (fenceIface tp).v)) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗
          structFieldRef etcdserverpb.TxnResponse go!"Succeeded" resp ↦□ false)) }}

end client
end concurrency
end EtcdGrove
end Perennial
