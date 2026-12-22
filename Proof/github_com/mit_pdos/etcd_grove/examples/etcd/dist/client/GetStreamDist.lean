/- Lean-first (no Rocq counterpart).

# `cli.GetStream` across machines (#101 item 7)

The streamed `Get` of `checkStream` (examples/etcd/dist/client/compact.go) on `New`'s client at an auth-off
view: the table's `RangeStream` entry (`etcdKvSvc_rangeStream`), the registrations it gives at an endpoint
serving a member (`rs_stream_at`, `rs_streams_at`), and `wp_cliGetStream`, `kv.GetStream.spec` (a hypothesis)
at the view entry's content: every chunk `c` the channel delivers at position `j` is a message `m` of the
stream's down queue at `j` with `c` its response, and the view's `etcdRangeStreamDnUV` of it; the stream's
request is `rangeWireOf (opGetModel key opts)` at the up queue's index 0 (the same request as `wp_cliGetR_at`'s).
`v3rpc.kvRangeStreamDescOk`, the KV stream a server stream, is etcdserverpb's initializer's
(`kvRangeStreamDescOk_of_init`, from `etcdserverpbDescs`).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kv__GetStream
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3
open etcd_dist

section calls
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`KV_ServiceDesc.Streams[0]` is a server stream** (etcdserverpb's fact, `etcdserverpbDescs`). -/
theorem kvRangeStreamDescOk_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ⊢ v3rpc.kvRangeStreamDescOk := by
  iintro #Hp
  ihave Hi : (go_etcd_io.etcd.cache.v3.etcdserverpbInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, ⟨%ssl, %sds, #Hs, #Hsds, %Hc⟩⟩
  unfold v3rpc.kvRangeStreamDescOk
  iexists ssl, sds
  iframe #
  ipureintro
  cases sds with
  | nil => simp at Hc
  | cons x xs =>
    simp at Hc
    exact ⟨by simp, fun sd hsd => by simp at hsd; subst hsd; exact Hc.1⟩

/-- The table's `RangeStream` entry. -/
theorem etcdKvSvc_rangeStream (γk : KVNames) :
    etcdKvSvc (GF := GF) (Gg := hG.goose_globalGS) γk go!"/etcdserverpb.KV/RangeStream" =
      some (.stream ⟨client.rangeReqWire, rangeStreamRespWire, fun _ _ => iprop(True),
        fun _ => etcdRangeStreamDnUV γk, fun _ => etcdRangeStreamSpecV γk⟩) := by
  unfold etcdKvSvc etcdKvSvcW
  simp (config := { decide := true })

/-- **An endpoint serving a member of an auth-off view registers the range stream at the view's content.** -/
theorem rs_stream_at [π : NetProtoGS] (a : GoString) (Γ : DistView) (mid : w64) (hauth : Γ.auth = false) :
    callerAddrAt (Gg := hG.goose_globalGS) a Γ mid ⊢
      isGrpcStreamMd (Req := v3rpc.pbRangeRequestS) (Rep := v3rpc.pbRangeStreamResponse) a
        go!"/etcdserverpb.KV/RangeStream" (fun _ _ => iprop(True))
        (fun _ => etcdRangeStreamSpecV (Gg := hG.goose_globalGS) Γ.kv) := by
  iintro #Ha
  iunfold callerAddrAt at Ha
  icases Ha with ⟨%σ, %Svc, #Ha, %hentry, -⟩
  iapply (isGrpcStreamMd_of_addr (Req := v3rpc.pbRangeRequestS) (Rep := v3rpc.pbRangeStreamResponse) (σ := σ)
    a go!"/etcdserverpb.KV/RangeStream" Svc (fun _ _ => iprop(True))
    (fun _ => etcdRangeStreamDnUV (Gg := hG.goose_globalGS) Γ.kv)
    (fun _ => etcdRangeStreamSpecV (Gg := hG.goose_globalGS) Γ.kv)
    (hentry _ _ (etcdSvc_kv Γ mid _ _ hauth (etcdKvSvc_rangeStream Γ.kv)))) $$ [Ha]
  iframe Ha
  iintro !> %md %γs
  iapply (etcdRangeStreamSpecV_own (GF := GF) (Gg := hG.goose_globalGS) Γ.kv) $$ %γs

/-- **Every endpoint of a client of an auth-off view registers the range stream at the view's content.** -/
theorem rs_streams_at [π : NetProtoGS] (Γ : DistView) (hauth : Γ.auth = false) :
    ∀ eps : List GoString,
      callerMembersAt (Gg := hG.goose_globalGS) eps Γ ⊢
      isGrpcStreamsMd (Req := v3rpc.pbRangeRequestS) (Rep := v3rpc.pbRangeStreamResponse) eps
        go!"/etcdserverpb.KV/RangeStream" (fun _ _ _ => iprop(True))
        (fun _ _ => etcdRangeStreamSpecV (Gg := hG.goose_globalGS) Γ.kv)
  | [] => by
    iintro -
    simp only [isGrpcStreamsMd]
    itrivial
  | [a] => by
    simp only [isGrpcStreamsMd, callerMembersAt]
    iintro Hm
    icases (BigSepL.bigSepL_cons).1 $$ Hm with ⟨⟨%mid, #Ha⟩, -⟩
    iapply rs_stream_at a Γ mid hauth $$ Ha
  | a :: b :: rest => by
    have ih := rs_streams_at Γ hauth (b :: rest)
    simp only [isGrpcStreamsMd]
    unfold callerMembersAt
    iintro Hm
    icases (BigSepL.bigSepL_cons).1 $$ Hm with ⟨⟨%mid, #Ha⟩, Hr⟩
    isplitl []
    · iapply rs_stream_at a Γ mid hauth $$ Ha
    iapply ih $$ [Hr]
    unfold callerMembersAt
    iexact Hr

set_option maxHeartbeats 800000 in
/-- **`cli.GetStream(ctx, key, opts...)` across machines** (#101 item 7): on `nil` the channel's chunks, each
at position `j` a message of the stream's down queue at `j` with the view's `etcdRangeStreamDnUV` of it (`F`
of the lead's plan: `getStreamF`), and the stream's request `rangeWireOf (opGetModel key opts)` at the up
queue's index 0; else an error, not `nil`. -/
theorem wp_cliGetStream (wp_GetStream : kv.GetStream.spec (GF := GF) (hG := hG)) [π : NetProtoGS]
    (cl api : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (key : GoString)
    (opts_sl : GoSlice) (opts : List (OpFull → OpFull)) (R : IProp GF)
    (hauth : Γ.auth = false)
    (hp : ¬ opGetPanics opts ∧ (opGetModel key opts).t = W64 1)
    (hsz : opSizeOk (opGetModel key opts)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
        kvClientAt cl api eps V Γ ∗ v3rpc.kvRangeStreamDescOk ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗
        optsAtRes opts_sl opts R ∗ R }}
      (App (App (App (Val (cl @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!!
          go!"GetStream")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #opts_sl))
    {{ (ch : Loc) (err : GoInterface), RET (PairV #ch #err); levelTok 0 ∗ R ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ (γ : SpscNames) (γs : StreamNames),
            isSpsc γ ch (rangeStreamElem (getStreamF (etcdRangeStreamDnUV (Gg := hG.goose_globalGS) Γ.kv) γs))
              (fun _ : List go_etcd_io.etcd.client.v3.RangeStreamResponse => iprop(True)) ∗
            spscConsumer γ ([] : List go_etcd_io.etcd.client.v3.RangeStreamResponse) ∗
            upAt (Req := v3rpc.pbRangeRequestS) γs 0 (rangeWireOf (opGetModel key opts))) ∨
          ⌜err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hkc, #Hdesc, #Hctx, #Hce, #Hopts, HR⟩ HΦ
  iunfold kvClientAt at Hkc
  icases Hkc with ⟨#Hcl, -, #Hkf, #Hms⟩
  iunfold isNewClient at Hcl
  icases Hcl with ⟨-, -, ⟨%api', #Hkf', #Hobj⟩, -⟩
  ihave %Hag := typedPointsto_agree_wand _ _ _ _ _ $$ Hkf Hkf'
  have hapi : api' = api := by
    have h := ((interface_mkOk_inj _ _ _ _).1 Hag).2
    exact (go.intoVal_inj h).symm
  subst hapi
  ihave #Hstr := rs_streams_at Γ hauth eps $$ Hms
  rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_GetStream_unfold.method_unfold]
  wp_pures
  wp_auto
  wp_apply (wp_GetStream api' eps (fun _ _ => iprop(True))
    (fun _ _ => etcdRangeStreamSpecV (Gg := hG.goose_globalGS) Γ.kv)
    (etcdRangeStreamDnUV (Gg := hG.goose_globalGS) Γ.kv) ci cd key opts_sl opts R) $$ [Hlt HR]
    as %ch %err ⟨Hlt, HR, Hout⟩
  · iframe Hlt HR
    iframe #
    isplitl []
    · iintro !> %a %md %γs %Dn %_ HS
      unfold etcdRangeStreamSpecV
      iexact HS
    isplitl []
    · itrivial
    ipureintro; exact ⟨hp.1, hp.2, hsz⟩
  iapply HΦ
  iframe Hlt HR Hout

end calls

end etcd_dist_client
end EtcdGrove
end Perennial
