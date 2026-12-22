/-
Proof of `Spec/go_etcd_io/etcd/client/v3/txn__Commit.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.txn__CommitO
public import Spec.go_etcd_io.etcd.client.v3.retryKVClient__Txn
public import Spec.go_etcd_io.etcd.client.v3.ContextError
public import Perennial.Proof.sync.Link
public import Proof.go_etcd_io.etcd.client.v3.KVMembers
public import Proof.go_etcd_io.etcd.client.v3.TxnDepthLemmas
public import Proof.go_etcd_io.etcd.client.v3.TxnFrozenLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `t.Commit()` for any spec `Spec` registered for `Txn` at the connection (the transport's terms,
as the retry client's spec takes them; `txn.Commit.wp_proof` instantiates it with the members'
spec, `kvTxnSpec`): `txnCallOut`. Since 2026-10-28 (the auth plan's E3zc) the spec is
metadata-indexed (`GrpcSpecMd`; a plain one is `GrpcSpec.md`), its precondition at every metadata
an attempt on the connection `conn` of the builder's `*kv` `api` may deliver (`attemptPre`). -/
theorem txn.Commit.wp_proofGeneric (wp_retry_Txn : retryKVClient.Txn.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    txn.Commit.specG (GF := GF) (hG := hG) := by
  intro tp api0 conn0 addr ci om cd b Spec Q Ψe
  wp_start as ⟨Hlt, Htx, #Hom, #Hkv0, #Hobj0, #Hrpc, Hrun, %Hsz⟩
  iunfold txnObjAt at Htx
  icases Htx with ⟨%Htpn, %api, %cosl, %csl, %ssl, %fsl, %cps, %sps, %fps, %iw, #Hkvf, #Hkv, #Hctxf,
    #Hctx, #Hce, #Hmu, Hcif, Hcthen, Hcelse, Hiw, Hcmps, Hcsl, Hccap, #Hcpa, Hsus, Hssl, Hscap,
    #Hspa, Hfas, Hfsl, Hfcap, #Hfpa, #Hcof, #Hco⟩
  -- the builder's `*kv` is `api0`, over `conn0`
  ihave %Hapi : ⌜api = api0⌝ $$ []
  · iunfold txnKvIs at Hkv0
    icombine Hkvf Hkv0 gives %Heq
    ipureintro; exact Heq
  subst Hapi
  ihave #Hkv' := Hkv
  iunfold kvObjAt at Hkv'
  icases Hkv' with ⟨%rkv, %conn, %sl, #Hremote, #Hrkv, #Hconn, #Hcopts, #Hco'⟩
  ihave %Hconn0 : ⌜conn0 = conn⌝ $$ []
  · iapply (kvObjAtC_agree api conn0 conn addr addr)
    iframe Hobj0
    unfold kvObjAtC
    iexists rkv, sl
    iframe #
  subst Hconn0
  iunfold callOptsAt at Hco
  icases Hco with ⟨%vs, #Hvs, %Hcap, #Hok, %Hsc⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, -⟩
  ipersist Hcsl; ipersist Hssl; ipersist Hfsl
  ihave Hrun' : reqPre conn0 go!"/etcdserverpb.KV/Txn" addr vs
      (attemptPre conn0 om Spec (txnWireOf b.model) Q Ψe) $$ [Hrun]
  · iapply kvReqPre_conn api rkv conn0 go!"/etcdserverpb.KV/Txn" (.inr (.inr rfl)) addr vs _ Hsc $$ [Hrun]
    iframe Hremote Hrkv
    iapply txnReqPre_kv tp api addr $$ [Hrun]
    iframe Hrun
    unfold txnKvIs; iexact Hkvf
  wp_apply wp_retry_Txn rkv conn0 addr Spec Q ci om cd _ _ (txnWireOf b.model) cosl vs Ψe $$ [Hlt «$r0» Hrun']
    as %resp %err ⟨Hlt, -, Hres, Heo⟩
  · iframe #
    iframe
    isplitl []; rotate_left
    · ipureintro; exact ⟨rfl, Hsz.1.wire_lt, Hsz.2⟩
    unfold txnWireOf
    iapply txnReqFrozenAt_intro
    isplitl []
    · iexact Hcsl
    isplitl []
    · iexact Hcpa
    isplitl []
    · iexact Hssl
    isplitl []
    · iexact Hspa
    isplitl []
    · iexact Hfsl
    iexact Hfpa
  iunfold txnCallOut at Hres
  icases Hres with (⟨%Herr, Hm⟩ | ⟨%Herr, #Hse, #Hcl⟩)
  · subst Herr
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked]
    · inext; itrivial
    iapply HΦ
    iframe Hlt
    isplitr
    · iintro %h; exact absurd rfl h
    unfold txnCallOut
    ileft
    iframe Hm
    ipureintro; rfl
  · obtain ⟨Hne, Hce', Hnull⟩ := Herr
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      wp_auto
      -- the description `ContextError` keeps is the attempt's (`ifcErrOut`'s), or the error becomes
      -- the context's
      ihave Heo1 := Heo $$ %(by simp)
      iunfold ifcErrOut at Heo1
      icases Heo1 with ⟨%d, #Hd, Heo1⟩
      wp_apply wp_ContextError ci cd (GoInterface.ok ei) d $$ [$Hse $Hd] as %err' ⟨%Herr', #Hse', #Hclw, #Hd', -⟩
      · iframe #; ipureintro; exact fun _ => Hce'
      ihave #Hcl' := Hclw $$ Hcl
      wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked]
      · inext; itrivial
      iapply HΦ
      iframe Hlt
      isplitl [Heo1]
      · iintro %h
        icases Hd' with (Hd' | #hctx)
        · icases Hd' with (%hd | #Hd2)
          · exact absurd hd (by simp)
          ileft
          iapply (ifcErrOut_intro _ _ _ _ d) $$ Hd2 Heo1
        · iright
          iexact hctx
      unfold txnCallOut
      iright
      iframe #
      ipureintro
      exact ⟨(Herr'.2 (by simp)).1, (Herr'.2 (by simp)).2, rfl⟩

/-- `t.Commit()` over a `*kv` of the members (D44): `txn.Commit.wp_proofGeneric` at the members' spec,
registered by their registrations (`kvRegs_rpcTxn`) and met by the caller's side (`txnSpec_of`). -/
theorem txn.Commit.wp_members (wp_retry_Txn : retryKVClient.Txn.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    txn.Commit.specM (GF := GF) (hG := hG) := by
  intro tp ms ci cd b c F Q
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Hregs, %Hp, #Hk, Hu, %Hsz⟩ HΦ
  icases txnObjAt_kv tp (ms.map SrvAt.addr) ci cd b $$ Hobj with ⟨%api, %conn, #Hkv, #Hkc, Hobj⟩
  icases txnObjAt_outMD tp (ms.map SrvAt.addr) ci cd b $$ Hobj with ⟨Hobj, %om, #Hom⟩
  -- the plain spec at every metadata (`GrpcSpec.md`)
  iapply (txn.Commit.wp_proofGeneric wp_retry_Txn wp_ContextError tp api conn (ms.map SrvAt.addr) ci om cd b
    (GrpcSpec.md (kvTxnSpec ms)) (txnAns ms c F (txnWireOf b.model) Q) (fun _ => iprop(True)))
    $$ [Hlt Hobj Hu]
  · iframe #
    iframe Hlt Hobj
    isplitl []
    · iapply (isGrpcRpcs_md _ _ _).1; iapply (kvRegs_rpcTxn ms) $$ Hregs
    isplitl [Hu]; rotate_left
    · ipureintro; exact ⟨Hsz, Hp.2.1⟩
    iapply (txnReqPre_wand tp (ms.map SrvAt.addr) (knownAt ms c F) _ _
      ((txnSpec_of ms c F (txnWireOf b.model) Q Hp.1 Hp.2.2).trans
        (attemptPre_md conn om (kvTxnSpec ms) _ _)))
    iframe Hk Hu
  inext
  iintro %resp %err ⟨Hlt, -, Hout⟩
  iapply HΦ
  iframe Hlt Hout

/-- `txn.Commit.wp_members` within the workload `wl` (FIT (A) step 2, #81): the members' bounded spec
(`kvTxnSpecWl`, `kvRegsW_rpcTxn`, `txnSpecW_of`). -/
theorem txn.Commit.wp_membersW (wp_retry_Txn : retryKVClient.Txn.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    txn.Commit.specMW (GF := GF) (hG := hG) := by
  intro tp ms wl ci cd b c F Q
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Hregs, %Hp, #Hk, Hu, %Hsz⟩ HΦ
  icases txnObjAt_kv tp (ms.map SrvAt.addr) ci cd b $$ Hobj with ⟨%api, %conn, #Hkv, #Hkc, Hobj⟩
  icases txnObjAt_outMD tp (ms.map SrvAt.addr) ci cd b $$ Hobj with ⟨Hobj, %om, #Hom⟩
  iapply (txn.Commit.wp_proofGeneric wp_retry_Txn wp_ContextError tp api conn (ms.map SrvAt.addr) ci om cd b
    (GrpcSpec.md (kvTxnSpecWl ms wl)) (txnAns ms c F (txnWireOf b.model) Q) (fun _ => iprop(True)))
    $$ [Hlt Hobj Hu]
  · iframe #
    iframe Hlt Hobj
    isplitl []
    · iapply (isGrpcRpcs_md _ _ _).1; iapply (kvRegsW_rpcTxn wl ms) $$ Hregs
    isplitl [Hu]; rotate_left
    · ipureintro; exact ⟨Hsz, Hp.2.1⟩
    iapply (txnReqPre_wand tp (ms.map SrvAt.addr) (knownAt ms c F) _ _
      ((txnSpecW_of ms wl c F (txnWireOf b.model) Q Hp.1 Hp.2.2.1 Hp.2.2.2).trans
        (attemptPre_md conn om (kvTxnSpecWl ms wl) _ _)))
    iframe Hk Hu
  inext
  iintro %resp %err ⟨Hlt, -, Hout⟩
  iapply HΦ
  iframe Hlt Hout

/-- `t.Commit()` on a builder over a `*kv` of etcd's KV `γ` (D44; stage A, 2026-11-27):
`txn.Commit.wp_proofGeneric` at the view spec the `*kv`'s endpoints register (`isKv`,
`kvRegsV_rpcTxn`; the builder's connection the `*kv`'s, `txnObjAt_conn`), met by the caller's update
at `γ` (`txnPre_V`); the reply facts are the spec's (`txnStOk`). The one proof of `txn.Commit` (#100): the reply's key-values' `Key`
fields owned (`txn.Commit.specO`); `txn.Commit.spec` is its corollary (`txn.Commit.wp_proof`, below). -/
theorem txn.Commit.wp_proofO (wp_retry_Txn : retryKVClient.Txn.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    txn.Commit.specO (GF := GF) (hG := hG) := by
  intro tp addr api γ wl dup ci cd b Q
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Hkt, #Hkv, %Hp, %Hw, Hu, %Hsz⟩ HΦ
  icases txnAuL_split dup api γ wl (txnWireOf b.model) Q $$ Hu with (Hu | ⟨%Hd, #HkL, Hu⟩)
  rotate_left
  · -- (#90) the leased arm: the wide view spec at `isKvL`'s endpoints
    iunfold isKvL at HkL
    icases HkL with ⟨%addrs, #Hko, #Hregs, #Hnr⟩
    ihave Hobj := txnObjAt_conn tp api addr addrs ci cd b $$ [Hobj]
    · iframe Hobj; iframe #
    icases txnObjAt_kv tp addrs ci cd b $$ Hobj with ⟨%api', %conn, #Hkv', #Hkc, Hobj⟩
    icases txnObjAt_outMD tp addrs ci cd b $$ Hobj with ⟨Hobj, %om, #Hom⟩
    iapply (txn.Commit.wp_proofGeneric wp_retry_Txn wp_ContextError tp api' conn addrs ci om cd b
      (etcdTxnSpecVLW γ wl) (txnStOk γ (txnWireOf b.model) Q) (txnErrV (txnWireOf b.model) Q))
      $$ [Hlt Hobj Hu]
    · iframe #
      iframe Hlt Hobj
      isplitl []
      · iapply (isKvL_rpcTxn addrs γ wl) $$ Hregs
      isplitl [Hu]; rotate_left
      · ipureintro; exact ⟨Hsz, Hp.1⟩
      iapply (txnReqPre_of_upd tp addrs dup _ _
        (txnPre_VLW conn om γ wl (txnWireOf b.model) Q (fun hr => ⟨(Hp.2 hr).1, Hp.1, (Hp.2 hr).2⟩) Hd.1
          Hd.2 (Hw Hd.1)))
      isplitl []
      · iexact Hnr
      · iexact Hu
    inext
    iintro %resp %err ⟨Hlt, Heo, Hout⟩
    iapply HΦ
    iframe Hlt
    iunfold txnCallOut at Hout
    icases Hout with (⟨%Herr, Hm⟩ | ⟨%Herr, #Hse, #Hcl⟩)
    · ileft
      isplitr
      · ipureintro; exact Herr
      icases Hm with ⟨%m, Hm, Hs⟩
      iunfold txnStOk at Hs
      icases Hs with ⟨%σ, HQ, %Hs, #Hrv⟩
      iexists m, σ
      iframe Hm HQ Hrv
      ipureintro; exact Hs
    · iright
      isplitr
      · ipureintro; exact ⟨Herr.1, Herr.2.2⟩
      isplitr
      · unfold kvErr
        iframe #
        ipureintro; exact Herr.2.1
      -- (kvscw, #84) the error's description: the view's refusal outcome at it (`txnErrV`) if it is a
      -- handler's, for a client that sends a write once
      iintro %hdup
      subst hdup
      ihave #Hnr' := kvDupNR_noRefusal addrs go!"/etcdserverpb.KV/Txn" (.inr (.inr rfl)) $$ Hnr
      ihave ⟨%d, #Hd, W⟩ : iprop(∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
          (⌜d ∈ handlerDescs⌝ -∗ txnErrV (txnWireOf b.model) Q d)) $$ [Heo]
      · ihave Heo := Heo $$ %Herr.1
        icases Heo with (Heo | #Hc)
        · iunfold ifcErrOut at Heo
          icases Heo with ⟨%d, #Hd, Heo⟩
          iexists d
          iframe Hd
          iintro %hdh
          iapply Heo $$ %kvMethod_txn Hnr' %hdh
        · ihave ⟨%m, #Hm, %hm⟩ := ctxErrIs_descOut err Herr.2.1 $$ Hc
          iexists m
          iframe Hm
          iintro %hdh
          exact absurd hdh hm
      iexists d
      iframe Hd
      by_cases hdh : d ∈ handlerDescs
      · ihave H := W $$ %hdh
        iunfold txnErrV at H
        iexact H
      · isplit
        · iintro %he
          subst he
          exact absurd keyNotFoundDesc_mem_handlerDescs hdh
        · ipureintro
          rintro (he | he) <;> subst he
          · exact absurd dupKeyDesc_mem_handlerDescs hdh
          · exact absurd tooManyOpsDesc_mem_handlerDescs hdh
  ihave Hu := txnAu_updR dup γ (txnWireOf b.model) Q $$ Hu
  iunfold isKvW at Hkv
  icases Hkv with ⟨%addrs, #Hko, #Hregs, #Hnr⟩
  ihave Hobj := txnObjAt_conn tp api addr addrs ci cd b $$ [Hobj]
  · iframe Hobj; iframe #
  icases txnObjAt_kv tp addrs ci cd b $$ Hobj with ⟨%api', %conn, #Hkv', #Hkc, Hobj⟩
  icases txnObjAt_outMD tp addrs ci cd b $$ Hobj with ⟨Hobj, %om, #Hom⟩
  iapply (txn.Commit.wp_proofGeneric wp_retry_Txn wp_ContextError tp api' conn addrs ci om cd b
    (etcdTxnSpecVW γ wl) (txnStOk γ (txnWireOf b.model) Q) (txnErrV (txnWireOf b.model) Q))
    $$ [Hlt Hobj Hu]
  · iframe #
    iframe Hlt Hobj
    isplitl []
    · iapply (kvRegsVW_rpcTxn addrs γ wl) $$ Hregs
    isplitl [Hu]; rotate_left
    · ipureintro; exact ⟨Hsz, Hp.1⟩
    iapply (txnReqPre_of_upd tp addrs dup _ _
      (txnPre_VW conn om γ wl (txnWireOf b.model) Q (fun hr => ⟨(Hp.2 hr).1, Hp.1, (Hp.2 hr).2⟩) Hw))
    isplitl []
    · iexact Hnr
    · iexact Hu
  inext
  iintro %resp %err ⟨Hlt, Heo, Hout⟩
  iapply HΦ
  iframe Hlt
  iunfold txnCallOut at Hout
  icases Hout with (⟨%Herr, Hm⟩ | ⟨%Herr, #Hse, #Hcl⟩)
  · ileft
    isplitr
    · ipureintro; exact Herr
    icases Hm with ⟨%m, Hm, Hs⟩
    iunfold txnStOk at Hs
    icases Hs with ⟨%σ, HQ, %Hs, #Hrv⟩
    iexists m, σ
    iframe Hm HQ Hrv
    ipureintro; exact Hs
  · iright
    isplitr
    · ipureintro; exact ⟨Herr.1, Herr.2.2⟩
    isplitr
    · unfold kvErr
      iframe #
      ipureintro; exact Herr.2.1
    -- (kvscw, #84) the error's description: the view's refusal outcome at it (`txnErrV`) if it is a
    -- handler's, for a client that sends a write once
    iintro %hdup
    subst hdup
    ihave #Hnr' := kvDupNR_noRefusal addrs go!"/etcdserverpb.KV/Txn" (.inr (.inr rfl)) $$ Hnr
    ihave ⟨%d, #Hd, W⟩ : iprop(∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
        (⌜d ∈ handlerDescs⌝ -∗ txnErrV (txnWireOf b.model) Q d)) $$ [Heo]
    · ihave Heo := Heo $$ %Herr.1
      icases Heo with (Heo | #Hc)
      · iunfold ifcErrOut at Heo
        icases Heo with ⟨%d, #Hd, Heo⟩
        iexists d
        iframe Hd
        iintro %hdh
        iapply Heo $$ %kvMethod_txn Hnr' %hdh
      · ihave ⟨%m, #Hm, %hm⟩ := ctxErrIs_descOut err Herr.2.1 $$ Hc
        iexists m
        iframe Hm
        iintro %hdh
        exact absurd hdh hm
    iexists d
    iframe Hd
    by_cases hdh : d ∈ handlerDescs
    · ihave H := W $$ %hdh
      iunfold txnErrV at H
      iexact H
    · isplit
      · iintro %he
        subst he
        exact absurd keyNotFoundDesc_mem_handlerDescs hdh
      · ipureintro
        rintro (he | he) <;> subst he
        · exact absurd dupKeyDesc_mem_handlerDescs hdh
        · exact absurd tooManyOpsDesc_mem_handlerDescs hdh

/-- `txn.Commit.spec`: `txn.Commit.wp_proofO` through `txn.Commit.spec_of_specO` (the reply persisted). -/
theorem txn.Commit.wp_proof
    (wp_retry_Txn : retryKVClient.Txn.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    txn.Commit.spec (GF := GF) (hG := hG) :=
  txn.Commit.spec_of_specO (txn.Commit.wp_proofO wp_retry_Txn wp_ContextError)

end proof

end EtcdGrove
end Perennial
