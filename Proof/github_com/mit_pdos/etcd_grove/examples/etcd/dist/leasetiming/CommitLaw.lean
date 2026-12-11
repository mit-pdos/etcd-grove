/-
Lean-first (no Rocq counterpart).

**The leased `Commit`'s success names live leases** (#90, P3; ledger 2026-12-09, "the leased `Commit`'s success names
live leases"): `txn.Commit.spec`'s leased arm (ledger 2026-12-08) at the cache's client (no workload restriction,
writes sent once), with a success post that also says the taken branch's puts name no lease or a live one of the
state the update fired at (`txn.PathsLeaseOk`), as etcd's `checkTxn` does before applying (`ErrLeaseNotFound`
otherwise, an error: the server's `txn.Txn.spec` already states `PathsLeaseOk` of an applied transaction). Until
2026-12-09 the spec's success post omitted it, so a reply could say `Succeeded` of an acquisition whose lease was gone (the update then
committing nothing, `kvOpStep`): `get`'s owned entry needs the lease live to claim R2's element (`ltNode_acqAu`).

Stated as a law (`abbrev commitLeased.law : Prop`, as `ClientLaws.lean`'s): its post keeps only what `get` reads
(weaker than the spec's), its pre the spec's leased arm. Since `txn.Commit.spec`'s success post states the conjunct
(the ledger entry's change, coordinator-E #84 7554780481) the law is a consequence of the spec alone,
`commitLeased_law_holds` (here, defs tier: no linked result), and `cache.get.wp_proof` takes the spec.

Defs tier.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.txn__Commit

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI go_etcd_io.etcd.api.v3 client go_etcd_io.etcd.server.v3.etcdserver

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The leased `Commit`, its success naming live leases** (see the file header). -/
abbrev commitLeased.law : Prop :=
  ∀ (txn_ptr : Loc) (addr : List GoString) (kv : Loc) (γ : KVNames)
    (ctx : GoInterfaceOk) (ctx_desc : context.ContextDesc (IProp GF)) (b : TxnBuild)
    (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      txnObjAt txn_ptr addr ctx ctx_desc b ∗ txnKvIs txn_ptr kv ∗ isKvW kv γ none false ∗
      ⌜txnDepthOk (txnWireOf b.model) ∧ (txnRefusal (txnWireOf b.model) = none →
        txnNestOk (txnWireOf b.model) ∧
        (txn.txnReadonly (txnWireOf b.model) = true → txnModelIn (txnWireOf b.model)))⌝ ∗
      ⌜txn.txnReadonly (txnWireOf b.model) = false ∧ γ.lm = .revocable ∧ txnPlainL (txnWireOf b.model)⌝ ∗
      client.isKvL kv γ none false ∗
      AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ (kvOpStep (.txn (txnWireOf b.model)) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }> ∗
      ⌜txnSizeOk (txnWireOf b.model)⌝ }}
    (App (Val (txn_ptr @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty @!! go!"Commit"))
      (Val #()))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : TxnRespM) (σ : KVState), txnRespMsg resp m ∗ Q σ ∗
        ⌜m.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf b.model)).1 ∧
          opRespsRel false ((txnWireOf b.model).branch m.succeeded)
            (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf b.model)).2.2 m.resps ∧
          txn.PathsLeaseOk σ.kvs σ.leases.ids ((txnWireOf b.model).branch m.succeeded)⌝) ∨
      ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

/-- `commitLeased.law` from `txn.Commit.spec`: its leased arm at `wl = none`, `dup = false` (`KVOp.inWO_none`), the
success post weakened to what the law keeps (a writing transaction's `Q σ` and `PathsLeaseOk`). -/
theorem commitLeased_law_holds (wp_Commit : EtcdGrove.txn.Commit.spec (GF := GF) (hG := hG)) :
    commitLeased.law (GF := GF) (hG := hG) := by
  intro tp addr kv γ ci cd b Q
  iintro %Φ ⟨#Pc, Hlt, Hobj, Hkt, Hkv, %Hp, %Hl, HkL, Hu, %Hsz⟩ HΦ
  have hro := Hl.1
  iapply (wp_Commit tp addr kv γ none false ci cd b Q) $$ [Hlt Hobj Hkt Hkv HkL Hu]
  · iframe Pc Hlt Hobj Hkt Hkv
    isplitl []
    · ipureintro; exact Hp
    isplitl []
    · ipureintro; exact fun _ => KVOp.inWO_none _
    isplitl [HkL Hu]
    · iright
      simp only [BI.intuitionisticallyIf]
      iright; iright; iright
      iframe HkL Hu
      ipureintro; exact Hl
    · ipureintro; exact Hsz
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  iapply HΦ
  iframe Hlt
  simp only [hro, Bool.false_eq_true, ↓reduceIte]
  icases Hout with (⟨%He, %m, %σ, Hm, HQ, %Hr, -⟩ | ⟨%He, -⟩)
  · ileft
    isplitr
    · ipureintro; exact He
    iexists m, σ
    iframe Hm HQ
    ipureintro
    exact ⟨Hr.1, Hr.2.1, Hr.2.2.2.2.2.2.2.1 trivial⟩
  · iright
    ipureintro; exact He

end law

end leasetiming
end EtcdGrove
end Perennial
