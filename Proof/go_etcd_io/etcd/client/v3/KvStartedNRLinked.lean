/-
**etcd's KV service, started with its methods flagged as never refusing** (#92, 2026-12-17: in place of the
members' retired no-refusal axiom). `etcd_kv_started` (`Results.lean`) starts a member's gRPC server at
Go's configuration's table; here the start flags the five KV methods (`grpcStartSvc … etcdKVNR`,
`GrpcTys.lean`), whose run contracts through etcd's unary chain never refuse (`etcd_putRunNRM`, ...,
`KvNR*Linked.lean`, at an auth-off member with its TLS fallback off and its interceptors refusing nothing
on their own, `srvInterceptorNR`), and `grpc.serveNR` registers them with the flag (`etcdKVNRAt`), which a
client of the member reads (`isGrpcRpcsNR`, `kvWriteNR`). A
linking module (it applies the `…RunNRM` linked results). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.MsgCodecLinked
public import Proof.go_etcd_io.etcd.client.v3.KvNRPutLinked
public import Proof.go_etcd_io.etcd.client.v3.KvNRDeleteLinked
public import Proof.go_etcd_io.etcd.client.v3.KvNRTxnLinked
public import Proof.go_etcd_io.etcd.client.v3.KvNRCompactLinked

@[expose] public section

set_option pp.fullNames true
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **etcd's five KV methods, at their never-refusing run contracts' specs** (`etcdKVMethodsM` at the
member's mode, but `Compact` at the off-mode spec `etcdCompactSpec E ρ.rd`, `etcd_compactRunNRM`'s). -/
def etcdKVMethodsNR (q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (wl : Option KVWl) (cid mid : w64) : List (GrpcMethod GF) :=
  [⟨go!"/etcdserverpb.KV/Put", pbPutRequestT, pbPutResponseT, etcdPutSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid,
     (functions etcdserverpb._KV_Put_Handler []), interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q, pbPutRequestT_ok, pbPutResponseT_ok⟩,
   ⟨go!"/etcdserverpb.KV/Range", pbRangeRequestT, pbRangeResponseT, etcdRangeSpecM ρ.kv.au (srvTLSId s) E γr cid mid,
     (functions etcdserverpb._KV_Range_Handler []), interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q, pbRangeRequestT_ok, pbRangeResponseT_ok⟩,
   ⟨go!"/etcdserverpb.KV/DeleteRange", pbDeleteRangeRequestT, pbDeleteRangeResponseT,
     etcdDeleteSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid, (functions etcdserverpb._KV_DeleteRange_Handler []),
     interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q, pbDeleteRangeRequestT_ok, pbDeleteRangeResponseT_ok⟩,
   ⟨go!"/etcdserverpb.KV/Txn", pbTxnRequestT, pbTxnResponseT,
     etcdTxnSpecMWl ρ.kv.au (srvTLSId s) E ρ γr wl cid mid, (functions etcdserverpb._KV_Txn_Handler []),
     interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q, pbTxnRequestT_ok, pbTxnResponseT_ok⟩,
   ⟨go!"/etcdserverpb.KV/Compact", pbCompactionRequestT, pbCompactionResponseT,
     GrpcSpec.md (etcdCompactSpec E ρ.rd cid mid), (functions etcdserverpb._KV_Compact_Handler []),
     interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q, pbCompactionRequestT_ok, pbCompactionResponseT_ok⟩]

/-- **The flags at a member are what a client of it reads for its writes** (`kvWriteNR`, at the one
address). -/
theorem etcdKVNRAt_kvWriteNR (a : GoString) : etcdKVNRAt (GF := GF) a ⊢ kvWriteNR [a] := by
  iintro #H
  iunfold etcdKVNRAt at H
  icases H with ⟨#Hp, #Hr, #Hd, #Ht, -⟩
  unfold kvWriteNR
  iframe #

end defs

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **etcd's server serves its KV methods, never refusing, with others** (`etcd_kv_served_with` at a
table that flags the KV methods, `etcdKVNR`): from the KV methods' never-refusing run contracts
(`etcd_putRunNRM`, ...: at an auth-off member, `ρ.kv.au = false`, with its TLS fallback off,
`ClientCertAuthEnabled`, and its interceptors refusing nothing on their own, `srvInterceptorNR`), one
`grpc.serveNR` registers them with the flag (`etcdKVNRAt`) and `grpc.serveWith` the unflagged methods
`ms`. -/
theorem etcd_kv_served_withNR [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (addr : GoString) (p q s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64) (il im iu : GoFunc)
    (regs : List (GoString × GoFunc × GoInterface)) (sms : List (GrpcStreamMethod GF)) (ms : List (GrpcMethod GF))
    (hregs : ∀ x ∈ etcdKVRegs (GF := GF) q, x ∈ regs)
    (hms : ∀ m ∈ ms, (m.name, m.handler, m.srv) ∈ regs)
    (hmt : ∀ m ∈ ms, etcdTys (GF := GF) m.name = some (m.Req, m.Rep))
    (hmnr : ∀ m ∈ ms, etcdKVNR m.name = false) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hn : sint.Z n = (etcdMaxTxnOps : Int)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorNR il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorNR im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk ∗
        grpcServerAt addr [il, im, iu] regs etcdTys sms etcdKVNR ∗ srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        (□ [∗list] m ∈ ms, grpcRunOkMd #m.handler m.srv [il, im, iu] m.spec) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      |={⊤}=> isGrpcRpcMd addr go!"/etcdserverpb.KV/Put" (etcdPutSpecEWl E ρ.rd wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Range" (etcdRangeSpecE E γr cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecWl E ρ.rd wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Txn" (etcdTxnSpecEWl E ρ.rd γr wl cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/Compact" (etcdCompactSpec E ρ.rd cid mid) ∗
        ([∗list] m ∈ ms, isGrpcRpcMd addr m.name m.spec) ∗
        etcdKVNRAt addr := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, #Hl, #Hb, #Hrp, #Hxs,
    #Hpin, #Hcca⟩
  ihave #Hmp := etcd_putRunNRM p q s E ρ γr wl cid mid n il im iu hau hρ HL $$ []
  · iframe #; ipureintro; exact Hany
  ihave #Hmr := etcd_rangeRunNRM p q s E ρ γr wl cid mid n il im iu hau HL $$ []
  · iframe #; ipureintro; exact Hany
  ihave #Hmd := etcd_deleteRunNRM p q s E ρ γr wl cid mid n il im iu hau HL $$ []
  · iframe #; ipureintro; exact Hany
  ihave #Hmt := etcd_txnRunNRM p q s E ρ γr wl cid mid n il im iu hau hρ HL hn $$ []
  · iframe #; ipureintro; exact Hany
  ihave #Hmc := etcd_compactRunNRM p q s E ρ γr wl cid mid n il im iu hau hρ HL $$ []
  · iframe #
  imod (grpc.serveNR addr [il, im, iu] regs etcdTys sms etcdKVNR (etcdKVMethodsNR q s E ρ γr wl cid mid)
    (by
      intro x hx
      apply hregs
      simp only [etcdKVMethodsNR, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [etcdKVRegs])
    (by
      intro x hx
      simp only [etcdKVMethodsNR, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp)
    (by
      intro x hx
      simp only [etcdKVMethodsNR, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [etcdKVNR])) $$ [] with Hkv
  · iframe Hl
    imodintro
    unfold etcdKVMethodsNR
    iapply bigSepL_cons_intro'
    isplitl []
    · change Iris.ProofMode.Entails' _ (grpcRunNRMd (Req := pbPutRequestU) (Rep := pbPutResponse) _ _ _ _)
      iexact Hmp
    iapply bigSepL_cons_intro'
    isplitl []
    · change Iris.ProofMode.Entails' _ (grpcRunNRMd (Req := pbRangeRequestU) (Rep := pbRangeResponse) _ _ _ _)
      iapply (grpcRunNRMd_mono_upd (Req := pbRangeRequestU) (Rep := pbRangeResponse) _ _ _
        (neverNoSpace (etcdRangeSpecM ρ.kv.au (srvTLSId s) E γr cid mid)) (etcdRangeSpecM ρ.kv.au (srvTLSId s) E γr cid mid)
        (fun md o Φ Ψe => (etcdRangeSpecM_never ρ.kv.au (srvTLSId s) E γr cid mid md o Φ Ψe).trans BIUpdate.intro))
      iexact Hmr
    iapply bigSepL_cons_intro'
    isplitl []
    · change Iris.ProofMode.Entails' _ (grpcRunNRMd (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse) _ _ _ _)
      iapply (grpcRunNRMd_mono_upd (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse) _ _ _
        (neverNoSpace (etcdDeleteSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid)) (etcdDeleteSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid)
        (fun md o Φ Ψe => (etcdDeleteSpecMWl_never ρ.kv.au (srvTLSId s) E ρ wl cid mid md o Φ Ψe).trans BIUpdate.intro))
      iexact Hmd
    iapply bigSepL_cons_intro'
    isplitl []
    · change Iris.ProofMode.Entails' _ (grpcRunNRMd (Req := pbTxnRequestU) (Rep := pbTxnResponse) _ _ _ _)
      iexact Hmt
    iapply bigSepL_cons_intro'
    isplitl []
    · change Iris.ProofMode.Entails' _ (grpcRunNRMd (Req := pbCompactionRequestU)
        (Rep := pbCompactionResponse) (@! etcdserverpb._KV_Compact_Handler)
        (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q) [il, im, iu]
        (GrpcSpec.md (etcdCompactSpec E ρ.rd cid mid)))
      iapply (grpcRunNRMd_mono_upd (Req := pbCompactionRequestU) (Rep := pbCompactionResponse) _ _ _
        (neverNoSpace (GrpcSpec.md (etcdCompactSpec E ρ.rd cid mid))) (GrpcSpec.md (etcdCompactSpec E ρ.rd cid mid))
        (fun md o Φ Ψe => (grpcSpecMd_never (etcdCompactSpec E ρ.rd cid mid) md o Φ Ψe).trans BIUpdate.intro))
      iexact Hmc
    iapply BigSepL.bigSepL_nil.2
    itrivial
  imod (grpc.serveWith addr [il, im, iu] regs etcdTys sms etcdKVNR ms hms hmt hmnr) $$ [] with Hle
  · iframe Hl Hxs
  simp only [etcdKVMethodsNR, pbCompactionRequestT, pbCompactionResponseT, pbDeleteRangeRequestT,
    pbDeleteRangeResponseT, pbPutRequestT, pbPutResponseT, pbRangeRequestT, pbRangeResponseT, pbTxnRequestT,
    pbTxnResponseT]
  icases Hkv with ⟨⟨#H1, #N1⟩, ⟨#H2, #N2⟩, ⟨#H3, #N3⟩, ⟨#H4, #N4⟩, ⟨#H5, #N5⟩, -⟩
  rw [hau]
  ihave #H1' := isGrpcRpcMd_mono_upd _ _ _ _ (etcdPutSpecEWl_M (srvTLSId s) E ρ wl cid mid) $$ H1
  ihave #H2' := isGrpcRpcMd_mono_upd _ _ _ _ (etcdRangeSpecE_M (srvTLSId s) E γr cid mid) $$ H2
  ihave #H3' := isGrpcRpcMd_mono_upd _ _ _ _
    (etcdDeleteSpecMWl_of_M _ (srvTLSId s) E ρ wl cid mid (etcdDeleteSpecM_false (srvTLSId s) E ρ cid mid)) $$ H3
  ihave #H4' : isGrpcRpcMd addr go!"/etcdserverpb.KV/Txn" (etcdTxnSpecEWl E ρ.rd γr wl cid mid) $$ []
  · iapply (isGrpcRpcMd_mono_upd _ _ _ _ (etcdTxnSpecEWl_M (srvTLSId s) E ρ γr wl cid mid))
    irevert H4
    change Iris.ProofMode.Entails' _ (iprop(□ isGrpcRpcMd (Req := pbTxnRequestU) (Rep := pbTxnResponse) _ _ _ -∗
      isGrpcRpcMd (Req := pbTxnRequestU) (Rep := pbTxnResponse) _ _ _))
    iintro #H4
    iexact H4
  imodintro
  iframe Hle
  isplitl []
  · iexact H1'
  isplitl []
  · iexact H2'
  isplitl []
  · iapply (isGrpcRpc_md _ _ _).2; iexact H3'
  isplitl []
  · iexact H4'
  isplitl []
  · iapply (isGrpcRpc_md _ _ _).2; iexact H5
  unfold etcdKVNRAt
  iframe #

/-- **etcd's KV service, started never refusing, with other methods and streams** (`etcd_kv_started_with` at a table flagging the KV methods, `etcdKVNR`): the
start (`grpc.start'` at the flags) and `etcd_kv_served_withNR` at every address serving the start's
table term (a bridge's too). Its premises: `etcd_kv_started_with`'s, with the interceptors refusing nothing
on their own (`srvInterceptorNR`, `v3rpc.Server.spec`'s post) for their `srvInterceptorOk`, the member's
TLS fallback off (`ClientCertAuthEnabled`, `NewServer.spec`'s post), and the other methods `ms` unflagged.
`etcd_kv_startedNR` is the form without other methods. -/
theorem etcd_kv_started_withNR [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (addr : GoString) (gs q p s : Loc)
    (lis : GoInterface) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64)
    (il im iu ims is : GoFunc) (svcs : List GoString)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (ms : List (GrpcMethod GF))
    (sms : List (GrpcStreamMethod GF))
    (hregs : ∀ x ∈ v3rpc.kvRegs q, x ∈ regs)
    (hms : ∀ m ∈ ms, (m.name, m.handler, m.srv) ∈ regs)
    (hmt : ∀ m ∈ ms, etcdTys (GF := GF) m.name = some (m.Req, m.Rep))
    (hmnr : ∀ m ∈ ms, etcdKVNR m.name = false)
    (hsms : ∀ m ∈ sms, (m.name, m.handler, m.srv) ∈ sregs) (hsnd : (sms.map (·.name)).Nodup)
    (Hrf : grpcRepliesFit)
    (hnd : ((regs ++ sregs).map Prod.fst).Nodup) (hρ : ρ.rd = γr) (HL : srvLevels (GF := GF))
    (hn : sint.Z n = (etcdMaxTxnOps : Int)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorNR il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorNR im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk ∗
        (grpcSrvNew gs [il, im, iu] [ims, is] svcs regs sregs ∗ netListenerAt lis addr) ∗ netAddrLeft addr ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        (□ [∗list] m ∈ ms, grpcRunOkMd #m.handler m.srv [il, im, iu] m.spec) ∗
        (□ [∗list] m ∈ sms, grpcStreamRunOk #m.handler m.srv [ims, is] m.Up m.spec ∗
          □ ∀ md γ, m.spec md γ (m.dn md γ)) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      |={⊤}=> grpcServeTok gs lis addr (grpcStartSvc [il, im, iu] regs etcdTys sms etcdKVNR) ∗
        ([∗list] m ∈ sms, isGrpcStreamMd addr m.name m.Up m.spec) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Put" (etcdPutSpecEWl E ρ.rd wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Range" (etcdRangeSpecE E γr cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecWl E ρ.rd wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Txn" (etcdTxnSpecEWl E ρ.rd γr wl cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/Compact" (etcdCompactSpec E ρ.rd cid mid) ∗
        ([∗list] m ∈ ms, isGrpcRpcMd addr m.name m.spec) ∗
        etcdKVNRAt addr ∗
        grpcServerAt addr [il, im, iu] regs etcdTys sms etcdKVNR ∗
        □ (∀ a, grpcServerAt a [il, im, iu] regs etcdTys sms etcdKVNR ={⊤}=∗
          ([∗list] m ∈ sms, isGrpcStreamMd a m.name m.Up m.spec) ∗
          isGrpcRpcMd a go!"/etcdserverpb.KV/Put" (etcdPutSpecEWl E ρ.rd wl cid mid) ∗
          isGrpcRpcMd a go!"/etcdserverpb.KV/Range" (etcdRangeSpecE E γr cid mid) ∗
          isGrpcRpc a go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecWl E ρ.rd wl cid mid) ∗
          isGrpcRpcMd a go!"/etcdserverpb.KV/Txn" (etcdTxnSpecEWl E ρ.rd γr wl cid mid) ∗
          isGrpcRpc a go!"/etcdserverpb.KV/Compact" (etcdCompactSpec E ρ.rd cid mid) ∗
          ([∗list] m ∈ ms, isGrpcRpcMd a m.name m.spec) ∗
          etcdKVNRAt a) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, Hgs, Hleft, #Hb, #Hrp, #Hxs,
    #Hsms, #Hpin, #Hcca⟩
  icases Hgs with ⟨Hgs, Hgl⟩
  imod (grpc.start' gs lis addr [il, im, iu] [ims, is] svcs regs sregs etcdTys etcdTys_reg sms
    hsms hsnd Hrf hnd etcdKVNR) $$ [Hgs Hgl Hleft]
    with ⟨#Hat', -, Htok⟩
  · iframe Hgs Hgl Hleft Hsms
  ihave #Htab : iprop(□ ∀ a, grpcServerAt a [il, im, iu] regs etcdTys sms etcdKVNR ={⊤}=∗
      ([∗list] m ∈ sms, isGrpcStreamMd a m.name m.Up m.spec) ∗
      isGrpcRpcMd a go!"/etcdserverpb.KV/Put" (etcdPutSpecEWl E ρ.rd wl cid mid) ∗
      isGrpcRpcMd a go!"/etcdserverpb.KV/Range" (etcdRangeSpecE E γr cid mid) ∗
      isGrpcRpc a go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecWl E ρ.rd wl cid mid) ∗
      isGrpcRpcMd a go!"/etcdserverpb.KV/Txn" (etcdTxnSpecEWl E ρ.rd γr wl cid mid) ∗
      isGrpcRpc a go!"/etcdserverpb.KV/Compact" (etcdCompactSpec E ρ.rd cid mid) ∗
      ([∗list] m ∈ ms, isGrpcRpcMd a m.name m.spec) ∗
      etcdKVNRAt a) $$ []
  · iintro !> %a #Ha
    imod (etcd_kv_served_withNR a p q s E ρ γr wl cid mid n il im iu regs sms ms
      (by rw [etcdKVRegs_eq]; exact hregs) hms hmt hmnr hρ HL hn hau) $$ [] with H
    · iframe #; ipureintro; exact Hany
    ihave Hss := grpcServerAt_streams a [il, im, iu] [ims, is] regs sregs etcdTys sms hsms hsnd hnd
      etcdKVNR $$ [Ha Hsms]
    · iframe #
    imodintro
    iframe Hss
    iexact H
  imod Htab $$ %addr Hat' with ⟨Hss, #H1, #H2, #H3, #H4, #H5, H6, #H7⟩
  imodintro
  iframe; iframe #

/-- **etcd's KV service, started never refusing** (#92; `etcd_kv_started` at a table flagging the KV
methods): the server `v3rpc.Server` built and the listener `Listen` returned become, in a ghost step,
the right to serve `gs` on `lis` at the flagged table, its streams `sms` registered, etcd's specs of
`Put`, `Range`, `DeleteRange`, `Txn` and `Compact` registered at `addr` (as `etcd_kv_started`), and those
five methods never refusing at `addr` (`etcdKVNRAt addr`: the flags a client reads, `isGrpcRpcNR`), at
every address serving the start's table term too. Premises: `etcd_kv_started`'s, with the interceptors refusing nothing on their own (`srvInterceptorNR`,
`v3rpc.Server.spec`'s post) and the member's TLS fallback off (`ClientCertAuthEnabled`). -/
theorem etcd_kv_startedNR [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (addr : GoString) (gs q p s : Loc)
    (lis : GoInterface) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (cid mid n : w64)
    (il im iu ims is : GoFunc) (svcs : List GoString)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (sms : List (GrpcStreamMethod GF))
    (hregs : ∀ x ∈ v3rpc.kvRegs q, x ∈ regs)
    (hsms : ∀ m ∈ sms, (m.name, m.handler, m.srv) ∈ sregs) (hsnd : (sms.map (·.name)).Nodup)
    (Hrf : grpcRepliesFit)
    (hnd : ((regs ++ sregs).map Prod.fst).Nodup) (hρ : ρ.rd = γr) (HL : srvLevels (GF := GF))
    (hn : sint.Z n = (etcdMaxTxnOps : Int)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorNR il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorNR im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk ∗
        grpcSrvNew gs [il, im, iu] [ims, is] svcs regs sregs ∗ netListenerAt lis addr ∗ netAddrLeft addr ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        (□ [∗list] m ∈ sms, grpcStreamRunOk #m.handler m.srv [ims, is] m.Up m.spec ∗
          □ ∀ md γ, m.spec md γ (m.dn md γ)) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      |={⊤}=> grpcServeTok gs lis addr (grpcStartSvc [il, im, iu] regs etcdTys sms etcdKVNR) ∗
        ([∗list] m ∈ sms, isGrpcStreamMd addr m.name m.Up m.spec) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Put" (etcdPutSpecEWl E ρ.rd wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Range" (etcdRangeSpecE E γr cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecWl E ρ.rd wl cid mid) ∗
        isGrpcRpcMd addr go!"/etcdserverpb.KV/Txn" (etcdTxnSpecEWl E ρ.rd γr wl cid mid) ∗
        isGrpcRpc addr go!"/etcdserverpb.KV/Compact" (etcdCompactSpec E ρ.rd cid mid) ∗
        etcdKVNRAt addr ∗
        grpcServerAt addr [il, im, iu] regs etcdTys sms etcdKVNR ∗
        □ (∀ a, grpcServerAt a [il, im, iu] regs etcdTys sms etcdKVNR ={⊤}=∗
          ([∗list] m ∈ sms, isGrpcStreamMd a m.name m.Up m.spec) ∗
          isGrpcRpcMd a go!"/etcdserverpb.KV/Put" (etcdPutSpecEWl E ρ.rd wl cid mid) ∗
          isGrpcRpcMd a go!"/etcdserverpb.KV/Range" (etcdRangeSpecE E γr cid mid) ∗
          isGrpcRpc a go!"/etcdserverpb.KV/DeleteRange" (etcdDeleteSpecWl E ρ.rd wl cid mid) ∗
          isGrpcRpcMd a go!"/etcdserverpb.KV/Txn" (etcdTxnSpecEWl E ρ.rd γr wl cid mid) ∗
          isGrpcRpc a go!"/etcdserverpb.KV/Compact" (etcdCompactSpec E ρ.rd cid mid) ∗
          etcdKVNRAt a) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, Hgs, Hlis, Hleft, #Hb, #Hrp,
    #Hsms, #Hpin, #Hcca⟩
  imod (etcd_kv_started_withNR addr gs q p s lis E ρ γr wl cid mid n il im iu ims is svcs regs sregs [] sms
    hregs (by intro m hm; simp at hm) (by intro m hm; simp at hm) (by intro m hm; simp at hm)
    hsms hsnd Hrf hnd hρ HL hn hau) $$ [Hgs Hlis Hleft]
    with ⟨Htok, Hst, #H1, #H2, #H3, #H4, #H5, -, #HN, #Hsat, #Htab⟩
  · iframe Hleft
    iframe #
    isplitr
    · ipureintro; exact Hany
    isplitl [Hgs Hlis]
    · iframe Hgs Hlis
    iintro !>
    iapply BigSepL.bigSepL_nil.2
    itrivial
  imodintro
  iframe Htok Hst
  iframe H1 H2 H3 H4 H5 HN Hsat
  iintro !> %a #Ha
  try dsimp only
  imod Htab $$ %a Ha with ⟨Hss, #G1, #G2, #G3, #G4, #G5, -, #G6⟩
  imodintro
  iframe Hss; iframe #

end proofs

end client
end EtcdGrove
end Perennial
