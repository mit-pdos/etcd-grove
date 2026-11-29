/-
**A client view** (k8s-dist K8-60; the design `/shared/tmp/k8-59/client-design.md`, approved by the user
2026-11-29): what `kubernetes.Client`'s four methods (`Get`, `List`, `OptimisticPut`, `OptimisticDelete`)
need of the client they are called on, so that each has one spec (`Client.*.specV`) and one proof, of
which the in-process `Client.*.spec` (the members of `New`'s client) and the single-KV client of the dist
cluster (`kvClientIs`) are instances. The data are the k8s client interface's (`K8sEtcd`,
`EtcdClient.lean`: the KV names `kvs`, the error-soundness premise `live`, the method's `handle`, what the
client's `*kv` needs `kvAt`, what a transaction builder needs `txnAt`); the laws are Props over a view:

- `kvField`: the handle gives the client's `KV` field, a `*kv` with `kvAt`;
- `rangeLaw`: the `*kv`'s `Get` of a linearizable range, with a read update (or none) at each of `kvs`:
  the reply owned, at a state `σ` the update fired at, the server's answer at `σ`; or a client error
  which, for a range the server checks (`rangeCheck = none`) on a `live` client, is mvcc's
  future-revision error only after a read at a state below the revision asked (`k8s.rangeErrSound`).
  It is `kvGetFuture.law` (`KvDefs.lean`) with the one KV generalised to `kvs` and its error clause
  conditioned on `live`.

`inProc_rangeLaw` proves `rangeLaw` of the in-process view from `client.client_range_any.law` (the
context's own error, which `client_range_any`'s outcome also allows, has no `Is` method and is no
`EtcdError`, so `rangeErrSound`'s premise excludes it); `kv_rangeLaw` of a single-KV view from
`kvGetFuture.law`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.KvGetFuture
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.Defs
public import Proof.go_etcd_io.etcd.client.v3.ClientCallLaws
public import Proof.go_etcd_io.etcd.client.v3.InvTxnBuilder

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kubernetes

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver client

/-- **A client view** (see the file header). -/
structure ClientView (GF : BundledGFunctors) [GooseExts] where
  kvs : List KVNames
  live : Prop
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
          (⌜v3rpc.rangeCheck (rangeWireOf (opGetModel key opts)) = none ∧ W.live⌝ →
            k8s.rangeErrSound (rangeWireOf (opGetModel key opts)).base.rev (fun _ σ => Q σ) err)))) }}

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
  live := ∀ x ∈ ms, noRefusalAt x.addr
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
    as %resp %err ⟨Hlt, HR, Hout, #Heo⟩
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
  iintro %Hg2
  obtain ⟨hck, hlive⟩ := Hg2
  ihave Ho := Heo $$ %(sortValid_of_rangeCheck _ hck)
  iunfold client.rangeErrOut at Ho
  ihave Ho2 := Ho $$ %(And.intro Herr hlive)
  iunfold k8s.rangeErrSound
  -- the context's own error has no `Is` and is no `EtcdError` (incomingof Part B)
  icases Ho2 with (⟨%dd, #Hdd, #Ho2⟩ | %hctx)
  rotate_left
  · iunfold kvErr at Hke
    icases Hke with ⟨-, #Hse, -⟩
    ihave ⟨%dd, #Hdd⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
    iexists dd
    iframe Hdd
    imodintro
    iintro %Hd %Hty
    obtain ⟨e, he, hsh⟩ := hctx
    exact absurd (Hty e he hsh.2) hsh.1
  iexists dd
  iframe Hdd
  imodintro
  iintro %Hd %Hty
  iunfold client.rangeErrΨ at Ho2
  ihave Ho3 := Ho2 $$ %hck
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
  iintro %Hg2
  have hr : (rangeWireOf (opGetModel key gs)).base.rev = (opGetModel key gs).base.rev := rfl
  rw [hr]
  iapply Heo
  ipureintro; exact ⟨Hg2.1, hs⟩

end kv

end kubernetes
end EtcdGrove
end Perennial
