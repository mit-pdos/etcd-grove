/- Connect the returned ElectionServer directly to a client built by clientv3.New.
The lease and KV fields belong to that client and use the same server membership. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.ResumeServiceLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ContenderGetLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.SessionStartLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.v3election

open Iris Iris.BI Iris.ProofMode Net client concurrency etcd_dist etcd_dist_client
open go_etcd_io.etcd.server.v3.etcdserver
open _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3election

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.cache.v3.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- Proclaim and Resign need no watch. Both transactions use the same client
as the session helper, at the name from this request's LeaderKey. -/
theorem resumedClient_of_new [π : NetProtoGS]
    (c : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable)
    (hls : ∀ a b : w64, Γ.ls a = Γ.ls b → a = b)
    (hkeep : ContenderWrites γ) (name : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      isNewClient c eps V ∗ clientNoProxy c ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗
      kvLeaseRight Γ.kv ∗ kmInv γ ∗ kmReachedAt γ (W64 1) ⊢
    ∃ cx : GoInterface, sessionStartClient c cx ∗ sessionRevokeReady (EM := etcdModelOfKV γ) c ∗
      □ (⌜name ≠ []⌝ -∗ resumedClient (EM := etcdModelOfKV γ) c name) := by
  letI : EtcdModel GF := etcdModelOfKV γ
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty :=
    Or.inr (by go_type_set)
  iintro ⟨#Hpkg, #Hcl, #Hnp, #Hm, #HKR, #Hinv, #H1⟩
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Prpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  ihave #Pio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave ⟨%cx, #Hsc⟩ := sessionStartClient_of_new c eps V Γ hauth hlm hls hAs
    $$ [$Pc $Pio $Pctx $Hcl $Hnp $Hm $HKR]
  ihave #Hready : sessionRevokeReady (GF := GF) c $$ []
  · unfold sessionRevokeReady
    iintro !> %id #Hpermit
    iexfalso
    iexact Hpermit
  iexists cx
  iframe Hsc Hready
  iintro !> %hp
  ihave #Hce : ctxErrClientAll (GF := GF) $$ []
  · rw [show ctxErrClientAll (GF := GF) = ctxErrClientAllW by rfl]
    iapply client.ctxErrClientAllW_of context.wp_ErrAny hAs $$ Pctx
  ihave #Hsn : sortNamesOk (GF := GF) $$ []
  · iapply sortNamesOk_of_init hAs $$ [$Ppb $Prpc]
  ihave ⟨%api, #Hkv⟩ := kvClient_of_new c eps V Γ $$ [$Hcl $Hnp $Hm]
  ihave #HK : isKv (GF := GF) api γ.kv false $$ []
  · rw [hγ]
    iapply isKv_of_kvClientAt c api eps V Γ hauth $$ Hkv
  ihave #HL : isKvL (GF := GF) api γ.kv none false $$ []
  · rw [hγ]
    iapply isKvL_of_kvClientAt c api eps V Γ hauth $$ Hkv
  iunfold kvClientAt at Hkv
  icases Hkv with ⟨-, -, #HKV, -⟩
  have hl : γ.kv.lm = .revocable := by rw [hγ]; exact hlm
  ihave #Hg := isQueueKV_of_km api γ name hp $$ [$Pc $HK $Hinv $Hce $Hsn]
  ihave #Ht := isContenderTxnKV_of_km_preserving api γ hkeep hl name $$ [$Pc $HK $HL $Hinv $H1 $Hce]
  ihave #Hd := isContenderDeleteKV_of_km_preserving api γ hkeep name $$ [$Pc $HK $Hinv $H1 $Hce]
  ihave ⟨%cc, %cd, #Hf, #Hctx, #Hmd⟩ := isNewClient_context c eps V $$ Hcl
  unfold resumedClient contenderOps
  iexists kvIfaceOf api, cc, cd
  iframe HKV Hf Hctx Hmd Hg Ht Hd

/-- A successful update of a key under name records the guarded put and lease. -/
theorem ElectionServer.wp_Proclaim_network [π : NetProtoGS]
    (sv : GoInterfaceOk) (c req lk : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable)
    (hls : ∀ a b : w64, Γ.ls a = Γ.ls b → a = b)
    (hkeep : ContenderWrites γ)
    (vsl : GoSlice) (name key val : GoString) (rev lease : w64)
    (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ isElectionService sv c ∗
      isNewClient c eps V ∗ clientNoProxy c ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗
      kvLeaseRight Γ.kv ∗ kmInv γ ∗ kmReachedAt γ (W64 1) ∗
      ⌜v3rpc.etcdMaxRequestBytesOk maxReq⌝ ∗
      structFieldRef v3electionpb.ProclaimRequest go!"Leader" req ↦□ lk ∗
      (⌜lk = null⌝ ∨ leaderKeyAt lk name key rev lease ∗ ⌜name ≠ []⌝ ∗
        ⌜v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name ∧
          v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) key⌝) ∗
      structFieldRef v3electionpb.ProclaimRequest go!"Value" req ↦□ vsl ∗ vsl ↦*□ val ∗
      ⌜v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) val⌝ ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
    (App (App (Val #(methods sv.ty go!"Proclaim" sv.v))
      (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      proclaimReply (EM := etcdModelOfKV γ) lk name key val rev lease resp err }} := by
  letI : EtcdModel GF := etcdModelOfKV γ
  iintro %Φ ⟨#Hpkg, Hlt, #Hs, #Hcl, #Hnp, #Hm, #HKR, #Hinv, #H1, Hreq⟩ HΦ
  ihave ⟨%cx, #Hsc, #Hready, #Hops⟩ :=
    resumedClient_of_new c eps V Γ γ hγ hauth hlm hls hkeep name
      $$ [$Hpkg $Hcl $Hnp $Hm $HKR $Hinv $H1]
  iapply ElectionServer.wp_Proclaim_resumed sv c req lk cx vsl name key val rev lease ctx cs maxReq
    $$ [$Hpkg $Hlt $Hs $Hsc $Hready $Hops $Hreq] HΦ

/-- After a successful Resign, an in-prefix key no longer has the given creation revision. -/
theorem ElectionServer.wp_Resign_network [π : NetProtoGS]
    (sv : GoInterfaceOk) (c req lk : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable)
    (hls : ∀ a b : w64, Γ.ls a = Γ.ls b → a = b)
    (hkeep : ContenderWrites γ)
    (name key : GoString) (rev lease lo : w64)
    (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) (maxReq : Nat) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3election ∗
      levelTok 0 ∗ isElectionService sv c ∗
      isNewClient c eps V ∗ clientNoProxy c ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ∗
      kvLeaseRight Γ.kv ∗ kmInv γ ∗ kmReachedAt γ (W64 1) ∗
      etcdReached (EM := etcdModelOfKV γ) lo ∗ ⌜v3rpc.etcdMaxRequestBytesOk maxReq⌝ ∗
      structFieldRef v3electionpb.ResignRequest go!"Leader" req ↦□ lk ∗
      (⌜lk = null⌝ ∨ leaderKeyAt lk name key rev lease ∗ ⌜name ≠ []⌝ ∗
        ⌜v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name ∧
          v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) key⌝) ∗
      context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
    (App (App (Val #(methods sv.ty go!"Resign" sv.v))
      (Val #(GoInterface.ok ctx))) (Val #req))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      resignReply (EM := etcdModelOfKV γ) lk name key rev lo resp err }} := by
  letI : EtcdModel GF := etcdModelOfKV γ
  iintro %Φ ⟨#Hpkg, Hlt, #Hs, #Hcl, #Hnp, #Hm, #HKR, #Hinv, #H1, Hreq⟩ HΦ
  ihave ⟨%cx, #Hsc, #Hready, #Hops⟩ :=
    resumedClient_of_new c eps V Γ γ hγ hauth hlm hls hkeep name
      $$ [$Hpkg $Hcl $Hnp $Hm $HKR $Hinv $H1]
  iapply ElectionServer.wp_Resign_resumed sv c req lk cx name key rev lease lo ctx cs maxReq
    $$ [$Hpkg $Hlt $Hs $Hsc $Hready $Hops $Hreq] HΦ

end Perennial.EtcdGrove.v3election
