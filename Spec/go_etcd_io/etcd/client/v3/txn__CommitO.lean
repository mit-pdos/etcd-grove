/-
`(*clientv3.txn).Commit()` with the reply owned (#100, 2026-12-19): `txn.Commit.spec` with `client.txnRespMsgK` in place of
`txnRespMsg`, its key-values' `Key` fields, at every depth owned, as the registered reply model hands it out (`client/v3/InvKVConn.lean`;
evidence `examples/axiomcx/respkvown`): what `client/v3/namespace`'s wrapper writes (`unprefix…Response`). The one
proved spec of `txn.Commit` (`txn.Commit.wp_proofO`); `txn.Commit.spec` is its corollary (`txn.Commit.spec_of_specO`: `client.txnRespMsgK_persist`), as
`kv.Get.specO`. Not linked by `etc/gen-link.py`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.txn__Commit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `txn.Commit.spec` with the reply's key-values' `Key` fields owned (see the file header), and a writing transaction's update told that no
`NOSPACE` alarm was on when it fires, if the transaction holds a put (`kvOpAu1S`, `spaceOffAt`; #102 item 16). A leased transaction's update is
not told so: the members' contract for it (`txnUpdKVL`) says nothing of space, and no caller needs it. -/
abbrev txn.Commit.specO : Prop :=
  ∀ (txn_ptr : Loc) (addr : List GoString) (kv : Loc) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (ctx : GoInterfaceOk) (ctx_desc : context.ContextDesc (IProp GF)) (b : TxnBuild)
    (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (txnObjAt txn_ptr addr ctx ctx_desc b ∗ txnKvIs txn_ptr kv ∗ isKvW kv γ wl dup ∗
      ⌜txnDepthOk (txnWireOf b.model)⌝ ∗
      ⌜txn.txnReadonly (txnWireOf b.model) = false → KVOp.inWO wl (.txn (txnWireOf b.model))⌝ ∗
      (⌜txnRefusal (txnWireOf b.model) ≠ none⌝ ∨
      □?dup (⌜txn.txnReadonly (txnWireOf b.model) = true ∧ Q = fun _ => iprop(True)⌝ ∨
        (⌜txn.txnReadonly (txnWireOf b.model) = true ∧ txn.txnServedLocally (txnWireOf b.model) = false⌝ ∗
          □ AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ∨
        (⌜txn.txnReadonly (txnWireOf b.model) = false ∧ txn.txnPlainK (txnWireOf b.model)⌝ ∗
          kvOpAu1S γ (.txn (txnWireOf b.model)) Q) ∨
        -- (#90, ledger 2026-12-08) a leased writing transaction, at the revocable lease mode, over endpoints that
        -- serve `Txn` at the wide view spec (`isKvL`: the dist view's members)
        (⌜txn.txnReadonly (txnWireOf b.model) = false ∧ γ.lm = .revocable ∧ txnPlainL (txnWireOf b.model)⌝ ∗
            client.isKvL kv γ wl dup ∗
          AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV γ (kvOpStep (.txn (txnWireOf b.model)) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>))) ∗
      ⌜txnSizeOk (txnWireOf b.model)⌝) }}
    (App (Val (txn_ptr @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty @!! go!"Commit"))
      (Val #()))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : TxnRespM) (σ : KVState), client.txnRespMsgK resp m ∗
        (if txn.txnReadonly (txnWireOf b.model) then
          (if txn.txnServedLocally (txnWireOf b.model) then iprop(kvPast γ σ) else iprop(□ Q σ)) else Q σ) ∗
        ⌜m.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf b.model)).1 ∧
          client.txnRespsAt σ (txnWireOf b.model) m.succeeded m.resps ∧
          m.hdr.revision = W64 ((if txn.txnReadonly (txnWireOf b.model) then σ.rev else
            (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf b.model)).2.1).rev : Nat) : Int) ∧
          kvRevFits σ.rev ∧ kvLogOk σ ∧
          (txn.txnReadonly (txnWireOf b.model) = false →
            kvLogOk (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf b.model)).2.1)) ∧
          ¬ txnRefusedAt (txnWireOf b.model) σ ∧
          (txn.txnReadonly (txnWireOf b.model) = false →
            txn.PathsLeaseOk σ.kvs σ.leases.ids ((txnWireOf b.model).branch m.succeeded)) ∧
          txnRefusal (txnWireOf b.model) = none⌝ ∗
        -- (U1 of `notes/k8s-compactor-plan.md`, 2026-11-04, the user's approval) a writing
        -- transaction's reply's revision reached (`kvRevLb`, as `kv.Put.spec`'s)
        client.txnRevLb γ (txnWireOf b.model) m) ∨
      (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err ∗
        (⌜dup = false⌝ -∗ ∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
          ((⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗
              ∃ σ : KVState, Q σ ∗ ⌜txnRefusedAt (txnWireOf b.model) σ⌝) ∧
            ⌜d = go_etcd_io.etcd.cache.v3.dupKeyDesc ∨ d = go_etcd_io.etcd.cache.v3.tooManyOpsDesc →
              ∃ e : v3rpc.CheckErr,
                txnRefusal (txnWireOf b.model) = some e ∧ e.desc = d⌝)))) }}

/-- **`txn.Commit.spec` is a corollary**: the reply's message persisted (`client.txnRespMsgK_persist`), an update told less (`writeAu_told`). -/
theorem txn.Commit.spec_of_specO (h : txn.Commit.specO (GF := GF) (hG := hG)) : txn.Commit.spec (GF := GF) (hG := hG) := by
  intro tp addr api γ wl dup ci cd b Q
  iintro %Φ ⟨#Hp, Hlt, Hobj, #Hkt, #Hkv, %Hd, %Hw, Hu, %Hsz⟩ HΦ
  iapply wp_fupd
  ihave Hu := (or_mono_right (intuitionisticallyIf_mono (or_mono_right (or_mono_right (or_mono_left (sep_mono_right
    (writeAu_told γ (.txn (txnWireOf b.model)) Q))))))) $$ Hu
  iapply (h tp addr api γ wl dup ci cd b Q) $$ [Hlt Hobj Hu]
  · iframe Hp Hlt Hobj Hkt Hkv Hu
    ipureintro; exact ⟨Hd, Hw, Hsz⟩
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  icases Hout with (⟨%He, %m, %σ, Hm, Hr⟩ | Herr)
  · imod client.txnRespMsgK_persist _ _ $$ Hm with #Hm
    imodintro
    iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro; exact He
    iexists m, σ
    isplitl []
    · iexact Hm
    iexact Hr
  · imodintro
    iapply HΦ
    iframe Hlt
    iright
    iexact Herr

end spec

end EtcdGrove
end Perennial
