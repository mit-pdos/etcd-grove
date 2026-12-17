/-
**A client view** (k8s-dist K8-60; the design `/shared/tmp/k8-59/client-design.md`, approved by the user
2026-11-29): what `kubernetes.Client`'s four methods (`Get`, `List`, `OptimisticPut`, `OptimisticDelete`)
need of the client they are called on, so that each has one spec (`Client.*.specV`) and one proof, of
which the in-process `Client.*.spec` (the members of `New`'s client) and the single-KV client of the dist
cluster (`K8sEtcd.view` of `distEtcd`) are instances. The data are the k8s client interface's (`K8sEtcd`,
`EtcdClient.lean`: the KV names `kvs`, the error-soundness premise `live` (an `IProp`: in-process, no
endpoint refuses a range, `noRefusalFor`, #92), the method's `handle`, what the
client's `*kv` needs `kvAt`, what a transaction builder needs `txnAt`); the laws are Props over a view:

- `kvField`: the handle gives the client's `KV` field, a `*kv` with `kvAt`;
- `rangeLaw`: the `*kv`'s `Get` of a linearizable range, with a read update (or none) at each of `kvs`:
  the reply owned, at a state `σ` the update fired at, the server's answer at `σ`; or a client error
  which, for a range the server checks (`rangeCheck = none`) on a `live` client, is mvcc's
  future-revision error only after a read at a state below the revision asked (`k8s.rangeErrSound`).
  It is `kvGetFuture.law` (`KvDefs.lean`) with the one KV generalised to `kvs` and its error clause
  conditioned on `live`.

- `txnLaws` (K8-61): the `*kv`'s `Txn` from the handle to `txnAt` of the empty builder, the builder's
  `If`/`Then`/`Else` over `txnAt` (`K8sEtcd.Laws.kvTxn`/`txnIf`/`txnThen`/`txnElse`'s statements), and
  `Commit` of a builder holding a linkv transaction `clientTxn cs t e` with its update (`callUpd`: fired at
  most once for a write) at each of `kvs`: linkvtxn's `txn_Commit_st.law` with `txnAt` in place of the
  members' builder, registrations and `txnWriteOnce`.

`inProc_rangeLaw` proves `rangeLaw` of the in-process view from `client.client_range_any.law` (the
context's own error, which `client_range_any`'s outcome also allows, has no `Is` method and is no
`EtcdError`, so `rangeErrSound`'s premise excludes it); `kv_rangeLaw` of a single-KV view from
`kvGetFuture.law`. `inProc_txnLaws` proves `txnLaws` of the in-process view of a client sending a write at
most once (`clientWriteOnce`) from the builder's specs and `txn_Commit_st.law`; `kv_txnLaws` of a single-KV
view whose builder is over its `*kv` (`txnKvIs`) from the builder's specs and `txn.Commit.spec`
(`txnCommitKv_of`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.KvGetFuture
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.Defs
public import Proof.go_etcd_io.etcd.client.v3.ClientCallLaws
public import Proof.go_etcd_io.etcd.client.v3.InvTxnBuilder
public import Proof.go_etcd_io.etcd.client.v3.TxnPlainSpec
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.KvCommit
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallsLaws
public import Spec.go_etcd_io.etcd.client.v3.kv__Txn
public import Spec.go_etcd_io.etcd.client.v3.txn__If

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kubernetes

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver client etcd_txnlin

/-- **A client view** (see the file header). -/
structure ClientView (GF : BundledGFunctors) [GooseExts] where
  kvs : List KVNames
  live : IProp GF
  handle : Loc → IProp GF
  kvAt : Loc → IProp GF
  txnAt : Loc → GoInterfaceOk → context.ContextDesc (IProp GF) → TxnBuild → IProp GF

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The handle gives the client's `KV` field, a `*kv` with `kvAt` (`K8sEtcd.Laws.kvField`'s statement). -/
def ClientView.kvField (W : ClientView GF) : Prop :=
  ∀ cl : Loc, W.handle cl ⊢ ∃ api : Loc,
    EtcdGrove.clientF cl go!"KV" ↦□
      interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api ∗ □ W.kvAt api

/-- **The `*kv`'s linearizable range** (see the file header). -/
def ClientView.rangeLaw (W : ClientView GF) : Prop :=
  ∀ (kv : Loc) (ctx : GoInterfaceOk)
    (ctx_desc : context.ContextDesc (IProp GF)) (key : GoString) (opts_sl : GoSlice)
    (opts : List (OpFull → OpFull)) (R : IProp GF) (Q : KVState → IProp GF),
  (rangeWireOf (opGetModel key opts)).base.serializable = false →
  opSizeOk (opGetModel key opts) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (□ W.kvAt kv ∗
      ctxOk ctx ctx_desc ∗ ctxErrClient ctx ctx_desc ∗ optsAtRes opts_sl opts R ∗ R ∗
      sortNamesIf (opGetModel key opts).base.sortSet ∗
      ⌜¬ opGetPanics opts ∧ (opGetModel key opts).t = W64 1⌝ ∗
      □ ([∧list] γ ∈ W.kvs, ⌜Q = fun _ => iprop(True)⌝ ∨ kvReadAu γ Q)) }}
    (App (App (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Get")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #opts_sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (R ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : EtcdGrove.RangeRespM) (σ : KVState),
          EtcdGrove.rangeRespMsgO resp m ∗ □ Q σ ∗
          ⌜txn.srvRangeOk (rangeWireOf (opGetModel key opts))
              (σ.at (σ.readRev (rangeWireOf (opGetModel key opts)).base.rev)).kvs m.kvs m.more ∧
            m.count = txn.srvCount (rangeWireOf (opGetModel key opts))
              (σ.at (σ.readRev (rangeWireOf (opGetModel key opts)).base.rev)).kvs true ∧
            m.hdr.revision = W64 (σ.rev : Int) ∧
            σ.readRev (rangeWireOf (opGetModel key opts)).base.rev ≤ σ.rev ∧ kvRevFits σ.rev ∧
            ∀ v ∈ σ.kvs, v.value.length ≤ etcdKeyMax⌝) ∨
        (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ EtcdGrove.kvErr err ∗
          (⌜v3rpc.rangeCheck (rangeWireOf (opGetModel key opts)) = none⌝ → W.live -∗
            k8s.rangeErrSound (rangeWireOf (opGetModel key opts)).base.rev (fun _ σ => Q σ) err)))) }}

/-- **The transaction laws** (see the file header). (FIT (A) step 2, #81, S-7) Within the cluster's workload
`wl` (default `none`, no restriction): `commit` is asked only of a transaction within it (`KVOp.inWO`). -/
structure ClientView.txnLaws (W : ClientView GF) (wl : Option KVWl := none) : Prop where
  kvTxn : ∀ (cl api : Loc) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ W.handle cl ∗
        EtcdGrove.clientF cl go!"KV" ↦□
          interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api ∗
        W.kvAt api ∗ ctxOk ci cd ∗ ctxErrClient ci cd }}
      (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!! go!"Txn"))
        (Val #(GoInterface.ok ci)))
    {{ (t : GoInterface), RET #t; ∃ tp : Loc,
        ⌜t = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty) #tp⌝ ∗
        W.txnAt tp ci cd TxnBuild.empty }}
  txnIf : ∀ (tp : Loc) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (b : TxnBuild) (sl : GoSlice) (cs : List CmpModel),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ W.txnAt tp ci cd b ∗
        cmpsAt sl cs ∗ ⌜b.cif = false ∧ b.cthen = false ∧ b.celse = false⌝ }}
      (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty @!! go!"If")) (Val #sl))
    {{ RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty) #tp : GoInterface);
        W.txnAt tp ci cd { b with model := { b.model with cmps := b.model.cmps ++ cs }, cif := true } }}
  txnThen : ∀ (tp : Loc) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (b : TxnBuild) (sl : GoSlice) (os : List OpFull) (ops : List TxnOp),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ W.txnAt tp ci cd b ∗
        opsAt sl os ∗ ⌜os.map txnOpOf = ops.map some ∧ b.cthen = false ∧ b.celse = false⌝ }}
      (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty @!! go!"Then")) (Val #sl))
    {{ RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty) #tp : GoInterface);
        W.txnAt tp ci cd { b with model := { b.model with thenOps := b.model.thenOps ++ ops }, cthen := true } }}
  txnElse : ∀ (tp : Loc) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (b : TxnBuild) (sl : GoSlice) (os : List OpFull) (ops : List TxnOp),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ W.txnAt tp ci cd b ∗
        opsAt sl os ∗ ⌜os.map txnOpOf = ops.map some ∧ b.celse = false⌝ }}
      (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty @!! go!"Else")) (Val #sl))
    {{ RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty) #tp : GoInterface);
        W.txnAt tp ci cd { b with model := { b.model with elseOps := b.model.elseOps ++ ops }, celse := true } }}
  commit : ∀ (tp : Loc) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (b : TxnBuild)
      (Q : KVState → IProp GF) (cs : List (linkv.MCmp GoString GoString))
      (t e : List (linkv.MOp GoString GoString)), b.model = etcd_txnlin.clientTxn cs t e →
      t ++ e ≠ [] → txnSizeOk (txnWireOf b.model) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (W.txnAt tp ci cd b ∗
          ⌜KVOp.inWO wl (opIn (.txn cs t e))⌝ ∗
          ([∧list] γ ∈ W.kvs, etcd_txnlin.callUpd γ (.txn cs t e) Q)) }}
        (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.txn.ty @!! go!"Commit"))
          (Val #()))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
          ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : TxnRespM) (σ : KVState), txnRespMsg resp m ∗
            etcd_txnlin.callRes (.txn cs t e) Q σ ∗
            ⌜m.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
                (linkv.txnOf cs t e)).1 ∧
              client.opRespsRel false ((linkv.txnOf cs t e).branch m.succeeded)
                (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (linkv.txnOf cs t e)).2.2
                m.resps ∧
              m.hdr.revision = W64 ((if (linkv.MIn.txn cs t e).isWrite then
                (kvOpStep (opIn (.txn cs t e)) σ).rev else σ.rev : Nat) : Int) ∧
              kvRevFits σ.rev ∧ ∀ v ∈ σ.kvs, v.value.length ≤ etcdKeyMax⌝) ∨
            (⌜err ≠ GoInterface.nil⌝ ∗ EtcdGrove.kvErr err)) }}

end laws

section inproc
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The in-process view** of `New`'s client of the members `ms`, with `H` for what else the method's
handle holds (`clientWriteOnce` for the writes): the data of `inProcEtcd` (`EtcdClientInProc.lean`). -/
def inProcView [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (ms : List (SrvAt GF)) (V : WEnv GF) (H : Loc → IProp GF) : ClientView GF where
  kvs := ms.map (fun x => x.γr.kv)
  live := noRefusalFor go!"/etcdserverpb.KV/Range" (ms.map SrvAt.addr)
  handle cl := iprop(isNewClient cl (ms.map SrvAt.addr) V ∗ H cl ∗ [∗list] x ∈ ms, kvRegsAt x)
  kvAt api := iprop(EtcdGrove.kvObjAt api (ms.map SrvAt.addr) ∗ [∗list] x ∈ ms, kvRegsAt x)
  txnAt tp ci cd b := iprop(txnObjAt tp (ms.map SrvAt.addr) ci cd b ∗
    txnWriteOnce tp (ms.map SrvAt.addr) ∗ [∗list] x ∈ ms, kvRegsAt x)

theorem inProc_kvField [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (ms : List (SrvAt GF)) (V : WEnv GF) (H : Loc → IProp GF) :
    (inProcView ms V H).kvField := by
  intro cl
  simp only [inProcView]
  iintro ⟨Hcl, -, #Hregs⟩
  iunfold isNewClient at Hcl
  icases Hcl with ⟨-, -, ⟨%api, #Hkvf, #Hkv⟩, -⟩
  iexists api
  iframe Hkvf
  imodintro
  isplitl []
  · iexact Hkv
  · iexact Hregs

/-- **The in-process range law** from `client_range_any` (see the file header). -/
theorem inProc_rangeLaw [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (h_range_any : client_range_any.law (GF := GF) (hG := hG))
    (ms : List (SrvAt GF)) (V : WEnv GF) (H : Loc → IProp GF) :
    (inProcView ms V H).rangeLaw := by
  intro api ci cd key sl gs R Q hs hsz
  simp only [inProcView, BigAndL.bigAndL_map]
  iintro %Φ ⟨#Pc, Hlt, ⟨#Hobj, #Hregs⟩, #Hctx, #Hce, Hopts, HR, Hsn, %Hg, #Hu⟩ HΦ
  imod (srvStart_alloc (GF := GF) ms) with #Hst
  ihave #Hst' := srvStart_both ms $$ Hst
  have hm : ∀ (k : Nat) (x : SrvAt GF), ms[k]? = some x →
      iprop(⌜Q = fun _ => iprop(True)⌝ ∨ kvReadAu x.γr.kv Q) ⊢
      iprop(⌜Q = fun _ => iprop(True)⌝ ∨
        (⌜(rangeWireOf (opGetModel key gs)).base.serializable = false⌝ ∗ kvReadAu x.γr.kv Q)) :=
    fun _ _ _ => by
      iintro (%h | #h)
      · ileft; ipureintro; exact h
      · iright; iframe h; ipureintro; exact hs
  ihave #Hu' := (BigAndL.bigAndL_mono hm) $$ Hu
  wp_apply (h_range_any api ms (W64 0) ci cd key sl gs R Q [] hsz) $$ [$Hlt $Hopts $HR $Hsn]
    as %resp %err ⟨Hlt, HR, Hout, Heo⟩
  · iframe #
    ipureintro; exact Hg
  iapply HΦ
  iframe Hlt HR
  icases Hout with (⟨%Herr, %m, Hm, %x, %hx, #Hq⟩ | ⟨⟨%Herr, %Hrn⟩, #Hke⟩)
  · ileft
    isplitl []
    · ipureintro; exact Herr
    ihave Hs := rangeReply_state_at x.E x.γr (W64 0) x.cid x.mid _ [] Q m hs $$ Hq
    icases Hs with ⟨%σ, #HQ, %Hσ⟩
    iexists m, σ
    iframe Hm HQ
    ipureintro; exact Hσ
  iright
  isplitl []
  · ipureintro; exact ⟨Herr, Hrn⟩
  iframe Hke
  iintro %hck #Hlive
  ihave Ho := Heo $$ %(sortValid_of_rangeCheck _ hck)
  iunfold client.rangeErrOut at Ho
  ihave Ho2 := Ho $$ %Herr Hlive
  iunfold k8s.rangeErrSound
  -- the context's own error has no `Is` and is no `EtcdError` (incomingof Part B)
  icases Ho2 with (⟨%dd, #Hdd, #Ho2⟩ | %hctx)
  rotate_left
  · iunfold kvErr at Hke
    icases Hke with ⟨-, #Hse, -⟩
    ihave ⟨%dd, #Hdd⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
    iexists dd
    iframe Hdd
    obtain ⟨e, he, hsh⟩ := hctx
    isplitl []
    · imodintro
      iintro %Hd %Hty
      exact absurd (Hty e he hsh.2) hsh.1
    · imodintro
      iintro %Hd %Hty
      exact absurd (Hty e he hsh.2) hsh.1
  iexists dd
  iframe Hdd
  iunfold client.rangeErrΨ at Ho2
  ihave #Ho3 := Ho2 $$ %hck
  isplitl []
  · imodintro
    iintro %Hd %Hty
    icases Ho3 with ⟨Hf, -⟩
    ihave Hf2 := Hf $$ %Hd
    icases Hf2 with ⟨%x, %hx, #Hr⟩
    ihave Hs := rangeErrReply_future x.E x.γr (W64 0) [] _ Q hs $$ Hr
    icases Hs with ⟨%σ, #HQ, %Hσ⟩
    iexists (W64 0), σ
    iframe HQ
    ipureintro
    unfold sint.nat
    word
  · imodintro
    iintro %Hd %Hty
    icases Ho3 with ⟨-, Hc⟩
    ihave Hc2 := Hc $$ %Hd
    icases Hc2 with ⟨%x, %hx, #Hr⟩
    ihave Hs := rangeErrReply_compactedV x.E x.γr (W64 0) [] _ Q (Or.inr hs) $$ Hr
    icases Hs with ⟨%σ, %crev, #HQ, %Hσ⟩
    iexists (W64 0), σ, crev
    iframe HQ
    ipureintro; exact Hσ

/-- **The in-process transaction laws** of a client sending a write at most once (see the file header):
`inProcEtcd_laws`' `kvTxn`/`txnIf`/`txnThen`/`txnElse` over the view, and `Commit` by `txn_Commit_st`. -/
theorem inProc_txnLaws [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (wp_Txn : EtcdGrove.kv.Txn.spec (GF := GF) (hG := hG))
    (wp_If : EtcdGrove.txn.If.spec (GF := GF) (hG := hG))
    (wp_Then : EtcdGrove.txn.Then.spec (GF := GF) (hG := hG))
    (wp_Else : EtcdGrove.txn.Else.spec (GF := GF) (hG := hG))
    (h_txn_Commit_st : etcd_txnlin.txn_Commit_st.law (GF := GF) (hG := hG))
    (ms : List (SrvAt GF)) (V : WEnv GF) :
    (inProcView ms V (fun cl => clientWriteOnce cl (ms.map SrvAt.addr))).txnLaws where
  kvTxn := by
    intro cl api ci cd
    simp only [inProcView]
    iintro %Φ ⟨#Pc, ⟨#Hnc, #Hone, #Hregs⟩, #Hkvf, ⟨#Hkv, -⟩, #Hctx, #Hce⟩ HΦ
    ihave #Hwo : writeOnce (GF := GF) api (ms.map SrvAt.addr) $$ [Hone]
    · iunfold clientWriteOnce at Hone
      iunfold writeOnce
      iexact Hone
    wp_apply (wp_Txn api (ms.map SrvAt.addr) ci cd) as %t ⟨%tp, %Ht, Hobj, -⟩
    · iframe #
    iapply HΦ
    iexists tp
    isplitr
    · ipureintro; exact Ht
    iframe Hobj
    isplitl []
    · iunfold txnWriteOnce
      iunfold writeOnce at Hwo
      iexact Hwo
    iexact Hregs
  txnIf := by
    intro tp ci cd b sl cs
    simp only [inProcView]
    iintro %Φ ⟨#Pc, ⟨Hobj, Htwo, #Hregs⟩, #Hcs, %Hb⟩ HΦ
    wp_apply (wp_If tp (ms.map SrvAt.addr) ci cd b sl cs) $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro; exact Hb
    iapply HΦ
    iframe Hobj Htwo
    iexact Hregs
  txnThen := by
    intro tp ci cd b sl os ops
    simp only [inProcView]
    iintro %Φ ⟨#Pc, ⟨Hobj, Htwo, #Hregs⟩, #Hos, %Hb⟩ HΦ
    wp_apply ((EtcdGrove.txn.Then.spec_plain wp_Then) tp (ms.map SrvAt.addr) ci cd b sl os ops)
      $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro; exact Hb
    iapply HΦ
    iframe Hobj Htwo
    iexact Hregs
  txnElse := by
    intro tp ci cd b sl os ops
    simp only [inProcView]
    iintro %Φ ⟨#Pc, ⟨Hobj, Htwo, #Hregs⟩, #Hos, %Hb⟩ HΦ
    wp_apply ((EtcdGrove.txn.Else.spec_plain wp_Else) tp (ms.map SrvAt.addr) ci cd b sl os ops)
      $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro; exact Hb
    iapply HΦ
    iframe Hobj Htwo
    iexact Hregs
  commit := by
    intro tp ci cd b Q cs t e hb hne hsz
    simp only [inProcView, BigAndL.bigAndL_map]
    iintro %Φ ⟨#Pc, Hlt, ⟨Hobj, Htwo, #Hregs⟩, -, Hau⟩ HΦ
    imod (srvStart_alloc (GF := GF) ms) with #Hst
    iapply (h_txn_Commit_st tp ms ci cd b Q cs t e hb hne hsz) $$ [Hlt Hobj Htwo Hau] HΦ
    iframe Hlt Hobj Htwo Hau
    iframe #

/-- **The in-process view within the workload `wl`** (FIT (A) step 2, #81): `inProcView` over the members'
registrations within `wl` (`kvRegsAtW`). -/
def inProcViewW [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (ms : List (SrvAt GF)) (V : WEnv GF) (H : Loc → IProp GF) (wl : Option KVWl) : ClientView GF where
  kvs := ms.map (fun x => x.γr.kv)
  live := noRefusalFor go!"/etcdserverpb.KV/Range" (ms.map SrvAt.addr)
  handle cl := iprop(isNewClient cl (ms.map SrvAt.addr) V ∗ H cl ∗ [∗list] x ∈ ms, kvRegsAtW wl x)
  kvAt api := iprop(EtcdGrove.kvObjAt api (ms.map SrvAt.addr) ∗ [∗list] x ∈ ms, kvRegsAtW wl x)
  txnAt tp ci cd b := iprop(txnObjAt tp (ms.map SrvAt.addr) ci cd b ∗
    txnWriteOnce tp (ms.map SrvAt.addr) ∗ [∗list] x ∈ ms, kvRegsAtW wl x)

theorem inProc_kvFieldW [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (ms : List (SrvAt GF)) (V : WEnv GF) (H : Loc → IProp GF) (wl : Option KVWl) :
    (inProcViewW ms V H wl).kvField := by
  intro cl
  simp only [inProcViewW]
  iintro ⟨Hcl, -, #Hregs⟩
  iunfold isNewClient at Hcl
  icases Hcl with ⟨-, -, ⟨%api, #Hkvf, #Hkv⟩, -⟩
  iexists api
  iframe Hkvf
  imodintro
  isplitl []
  · iexact Hkv
  · iexact Hregs

/-- **`inProc_txnLaws` within the workload `wl`**: `Commit` by `txn_Commit_stW`. -/
theorem inProc_txnLawsW [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (wp_Txn : EtcdGrove.kv.Txn.spec (GF := GF) (hG := hG))
    (wp_If : EtcdGrove.txn.If.spec (GF := GF) (hG := hG))
    (wp_Then : EtcdGrove.txn.Then.spec (GF := GF) (hG := hG))
    (wp_Else : EtcdGrove.txn.Else.spec (GF := GF) (hG := hG))
    (h_txn_Commit_stW : etcd_txnlin.txn_Commit_stW.law (GF := GF) (hG := hG))
    (ms : List (SrvAt GF)) (V : WEnv GF) (wl : Option KVWl) :
    (inProcViewW ms V (fun cl => clientWriteOnce cl (ms.map SrvAt.addr)) wl).txnLaws wl where
  kvTxn := by
    intro cl api ci cd
    simp only [inProcViewW]
    iintro %Φ ⟨#Pc, ⟨#Hnc, #Hone, #Hregs⟩, #Hkvf, ⟨#Hkv, -⟩, #Hctx, #Hce⟩ HΦ
    ihave #Hwo : writeOnce (GF := GF) api (ms.map SrvAt.addr) $$ [Hone]
    · iunfold clientWriteOnce at Hone
      iunfold writeOnce
      iexact Hone
    wp_apply (wp_Txn api (ms.map SrvAt.addr) ci cd) as %t ⟨%tp, %Ht, Hobj, -⟩
    · iframe #
    iapply HΦ
    iexists tp
    isplitr
    · ipureintro; exact Ht
    iframe Hobj
    isplitl []
    · iunfold txnWriteOnce
      iunfold writeOnce at Hwo
      iexact Hwo
    iexact Hregs
  txnIf := by
    intro tp ci cd b sl cs
    simp only [inProcViewW]
    iintro %Φ ⟨#Pc, ⟨Hobj, Htwo, #Hregs⟩, #Hcs, %Hb⟩ HΦ
    wp_apply (wp_If tp (ms.map SrvAt.addr) ci cd b sl cs) $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro; exact Hb
    iapply HΦ
    iframe Hobj Htwo
    iexact Hregs
  txnThen := by
    intro tp ci cd b sl os ops
    simp only [inProcViewW]
    iintro %Φ ⟨#Pc, ⟨Hobj, Htwo, #Hregs⟩, #Hos, %Hb⟩ HΦ
    wp_apply ((EtcdGrove.txn.Then.spec_plain wp_Then) tp (ms.map SrvAt.addr) ci cd b sl os ops)
      $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro; exact Hb
    iapply HΦ
    iframe Hobj Htwo
    iexact Hregs
  txnElse := by
    intro tp ci cd b sl os ops
    simp only [inProcViewW]
    iintro %Φ ⟨#Pc, ⟨Hobj, Htwo, #Hregs⟩, #Hos, %Hb⟩ HΦ
    wp_apply ((EtcdGrove.txn.Else.spec_plain wp_Else) tp (ms.map SrvAt.addr) ci cd b sl os ops)
      $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro; exact Hb
    iapply HΦ
    iframe Hobj Htwo
    iexact Hregs
  commit := by
    intro tp ci cd b Q cs t e hb hne hsz
    simp only [inProcViewW, BigAndL.bigAndL_map]
    iintro %Φ ⟨#Pc, Hlt, ⟨Hobj, Htwo, #Hregs⟩, %Hwl, Hau⟩ HΦ
    imod (srvStart_alloc (GF := GF) ms) with #Hst
    iapply (h_txn_Commit_stW tp ms wl ci cd b Q cs t e hb hne hsz) $$ [Hlt Hobj Htwo Hau] HΦ
    iframe Hlt Hobj Htwo Hau
    iframe #
    ipureintro; exact Hwl

end inproc

section kv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The range law of a single-KV view** (a client of one KV `γ` sending a write at most once, as the
dist cluster's) from `kvGetFuture.law`. -/
theorem kv_rangeLaw (h_get : kvGetFuture.law (GF := GF) (hG := hG)) (W : ClientView GF)
    (γ : KVNames) (hkvs : W.kvs = [γ]) (hkv : ∀ api, W.kvAt api = client.isKv api γ false) :
    W.rangeLaw := by
  intro api ci cd key sl gs R Q hs hsz
  simp only [hkvs, hkv]
  iintro %Φ ⟨#Pc, Hlt, #Hkv, #Hctx, #Hce, Hopts, HR, Hsn, %Hg, #Hu⟩ HΦ
  ihave #Hu := BigAndL.bigAndL_singleton.1 $$ Hu
  wp_apply (h_get api γ ci cd key sl gs R Q) $$ [$Hlt $Hopts $HR $Hsn]
    as %resp %err ⟨Hlt, HR, Hout⟩
  · iframe #
    isplitl []
    · ipureintro; exact Hg
    isplitl []
    · imodintro
      icases Hu with (%h | #Hr)
      · ileft; ipureintro; exact h
      · iright
        isplitl []
        · ipureintro; exact hs
        iunfold kvReadAu at Hr
        iunfold kvAu at Hr
        iexact Hr
    ipureintro; exact hsz
  iapply HΦ
  iframe Hlt HR
  icases Hout with (⟨%Herr, %m, %σ, Hm, HQ, %Hσ⟩ | ⟨⟨%Herr, %Hrn⟩, #Hke, #Heo⟩)
  · ileft
    isplitl []
    · ipureintro; exact Herr
    have hs' : (opGetModel key gs).base.serializable = false := hs
    isimp only [hs, hs', Bool.false_eq_true, ↓reduceIte] at HQ
    icases HQ with #HQ
    obtain ⟨hrevle, hsel, hcount, hrevσ, hb, hlog⟩ := Hσ
    iexists m, σ
    iframe Hm HQ
    ipureintro
    exact ⟨hsel, hcount, hrevσ, readRev_le_of hrevle, hb, kvLogOk_vals hlog⟩
  iright
  isplitl []
  · ipureintro; exact ⟨Herr, Hrn⟩
  iframe Hke
  iintro %Hg2 -
  have hr : (rangeWireOf (opGetModel key gs)).base.rev = (opGetModel key gs).base.rev := rfl
  rw [hr]
  iapply Heo
  ipureintro; exact ⟨Hg2, hs⟩

/-- **The transaction laws of a single-KV view** whose builder is over its `*kv` (see the file header):
`distEtcd_laws`' `kvTxn`/`txnIf`/`txnThen`/`txnElse` over the view, and `Commit` by `txnCommitKv_of`. -/
theorem kv_txnLaws (wp_Txn : EtcdGrove.kv.Txn.spec (GF := GF) (hG := hG))
    (wp_If : EtcdGrove.txn.If.spec (GF := GF) (hG := hG))
    (wp_Then : EtcdGrove.txn.Then.spec (GF := GF) (hG := hG))
    (wp_Else : EtcdGrove.txn.Else.spec (GF := GF) (hG := hG))
    (wp_Commit : EtcdGrove.txn.Commit.spec (GF := GF) (hG := hG)) (W : ClientView GF)
    (γ : KVNames) (hkvs : W.kvs = [γ]) (hkv : ∀ api, W.kvAt api = client.isKv api γ false)
    (htxn : ∀ tp ci cd b, W.txnAt tp ci cd b = iprop(∃ (addrs : List GoString) (api : Loc),
      txnObjAt tp addrs ci cd b ∗ txnKvIs tp api ∗ client.isKv api γ false)) :
    W.txnLaws where
  kvTxn := by
    intro cl api ci cd
    simp only [hkv, htxn]
    iintro %Φ ⟨#Pc, -, #Hkvf, #Hkv, #Hctx, #Hce⟩ HΦ
    ihave #Hkv' := Hkv
    iunfold client.isKv at Hkv'
    icases Hkv' with ⟨%addrs, #Hobj, -⟩
    wp_apply (wp_Txn api addrs ci cd) as %t ⟨%tp, %Ht, Hto, #Hkt⟩
    · iframe #
    iapply HΦ
    iexists tp
    isplitr
    · ipureintro; exact Ht
    iexists addrs, api
    iframe Hto
    iframe #
  txnIf := by
    intro tp ci cd b sl cs
    simp only [htxn]
    iintro %Φ ⟨#Pc, ⟨%addrs, %api, Hobj, #Hkt, #Hkv⟩, #Hcs, %Hb⟩ HΦ
    wp_apply (wp_If tp addrs ci cd b sl cs) $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro; exact Hb
    iapply HΦ
    iexists addrs, api
    iframe Hobj
    iframe #
  txnThen := by
    intro tp ci cd b sl os ops
    simp only [htxn]
    iintro %Φ ⟨#Pc, ⟨%addrs, %api, Hobj, #Hkt, #Hkv⟩, #Hos, %Hb⟩ HΦ
    wp_apply ((EtcdGrove.txn.Then.spec_plain wp_Then) tp addrs ci cd b sl os ops) $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro; exact Hb
    iapply HΦ
    iexists addrs, api
    iframe Hobj
    iframe #
  txnElse := by
    intro tp ci cd b sl os ops
    simp only [htxn]
    iintro %Φ ⟨#Pc, ⟨%addrs, %api, Hobj, #Hkt, #Hkv⟩, #Hos, %Hb⟩ HΦ
    wp_apply ((EtcdGrove.txn.Else.spec_plain wp_Else) tp addrs ci cd b sl os ops) $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro; exact Hb
    iapply HΦ
    iexists addrs, api
    iframe Hobj
    iframe #
  commit := by
    intro tp ci cd b Q cs t e hb hne hsz
    simp only [hkvs, htxn]
    iintro %Φ ⟨#Pc, Hlt, ⟨%addrs, %api, Hobj, #Hkt, #Hkv⟩, -, Hau⟩ HΦ
    ihave Hau1 := (BigAndL.bigAndL_singleton).1 $$ Hau
    iapply (txnCommitKv_of wp_Commit tp api addrs γ ci cd b Q cs t e hb hne hsz)
      $$ [Hlt Hobj Hau1] HΦ
    iframe Hlt Hobj Hau1
    iframe #

end kv

end kubernetes
end EtcdGrove
end Perennial
