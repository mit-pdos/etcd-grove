/- Lean-first (no Rocq counterpart).

**The auth-on view's entries for the auth queries** (#102 item 5): `etcdAuthQuerySpecV R Γ` (`SvcOnDefs.lean`), for the
five methods `R`. As `AuthOnAdminV.lean`'s and `AuthOnClientAdminO.lean`'s for the admin requests:

- `_M` (server): a caller of the entry meets the member's spec, its continuation under an update (the header's binding);
- `_mono`: the entry is monotone in its replies;
- `_Datt` (client): at an attempt whose token the client knows, from a lower bound `L₀`, the entry's precondition, its
  reply turned into the dist specs' `authAnsweredD`;
- `authQuery_attemptPre`: hence a query's precondition for any number of attempts at any of the members.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClientAdminO
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthQueryDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthQueryService

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

section entries
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The member's answer gives the view's**, under an update (the header's binding at the view). -/
theorem queryReplied_V (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (γa : auth.AuthNames) (γk : KVNames) (hM : E.authMode = .on γa) (hk : kvCongr ρ.kv γk)
    (hr : ρ.raft.raft.log = γk.rlog) (cl : Option Cluster) (tok : Option GoString) (q : auth.AuthQuery) (a : q.Ans)
    (L₀ : List EntryModel) :
    (□ (T -∗ False) ∗ R1Upd γa cl) ∗ v3rpc.queryReplied T E ρ tok q a L₀ ⊢
      |={⊤}=> queryRepliedV γk.rlog cl γk tok q a L₀ := by
  iintro ⟨⟨#HT, #HR⟩, H⟩
  iunfold v3rpc.queryReplied at H
  icases H with ⟨%hm, %L, %ha, #Hlb, #Hb⟩
  iunfold reqLbRes at Hlb
  icases Hlb with ⟨%Lr, #HLr, %Hlr⟩
  obtain ⟨hpre, hfr, -⟩ := Hlr
  imod hdrBindV_of_R1Upd T γa cl tok hm ⊤ CoPset.subseteq_top $$ [Hb] with #HbV
  · iframe HT HR; rw [← hM]; iexact Hb
  have hf : kvAuth ρ.kv L = kvAuth γk Lr := by
    unfold kvAuth; rw [← hfr, kvFold_kvCongr hk Lr]
  imodintro
  unfold queryRepliedV
  iexists hm, Lr
  isplitr
  · ipureintro; exact ⟨hpre, hf ▸ ha⟩
  isplitr
  · rw [← hr]; iexact HLr
  iexact HbV

theorem etcdAuthQuerySpecV_M {ReqC RespC : Type} (R : AuthQueryRpc ReqC RespC) (T : IProp GF) [Persistent T]
    (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid))
    (hk : kvCongr ρ.kv Γ.kv) (hr : ρ.raft.raft.log = Γ.kv.rlog) :
    ∀ md m Φ Ψe, memberAdmV T ρ Γ mid ∗ etcdAuthQuerySpecV R Γ md m Φ Ψe ⊢
      v3rpc.etcdAuthQuerySpecW R T E ρ md m (fun r => iprop(|={⊤}=> Φ r)) Ψe := by
  intro md m Φ Ψe
  unfold etcdAuthQuerySpecV v3rpc.etcdAuthQuerySpecW
  iintro ⟨⟨#HT, #HR, -⟩, #HΨe, %L₀, #HL₀, Hk⟩
  isplitr
  · iexact HΨe
  iexists L₀
  isplitl []
  · iunfold srvReqLogLb; rw [hr]; iexact HL₀
  iintro %c Hr
  imod (queryReplied_V T E ρ (Γ.au mid) Γ.kv hM hk hr Γ.cl _ _ _ L₀) $$ [Hr] with Hr
  · iframe HT HR Hr
  imodintro
  iapply Hk $$ %c Hr

theorem etcdAuthQuerySpecV_mono {Req Rep : ProtoMsg GF} (R : AuthQueryRpc Req.M Rep.M) (Γ : DistView) :
    postMonoMd (Req := Req) (Rep := Rep) (etcdAuthQuerySpecV (GF := GF) R Γ) := by
  intro md m Φ Φ' Ψe
  unfold etcdAuthQuerySpecV
  iintro ⟨⟨#HΨ, %L₀, #HL₀, Hk⟩, #Hw⟩
  isplitr
  · iexact HΨ
  iexists L₀
  iframe HL₀
  iintro %c Hr
  ihave Hr := Hk $$ %c Hr
  ispecialize Hw $$ %c Hr
  iexact Hw

/-- **The view's answer gives the dist specs'**, at the member `mid` that served the call. -/
theorem authAnsweredD_of_V [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (mid : w64)
    (tok : Option GoString) (q : auth.AuthQuery) (a : q.Ans) (L₀ : List EntryModel) :
    servedBy (GF := GF) (hG := hG) eps Γ mid ∗ tokAttV Γ.cl P om tok ∗ queryRepliedV Γ.kv.rlog Γ.cl Γ.kv tok q a L₀ ⊢
      authAnsweredD eps Γ γR P q a L₀ := by
  unfold authAnsweredD queryRepliedV
  iintro ⟨Hs, #Ha, %hm, %L, %Hd, #HL, #Hb⟩
  ihave %Hu := userOk_of_bindV Γ.cl P om ho tok hm $$ [Ha Hb]
  · iframe Ha Hb
  iexists mid, hm.username, L
  iframe Hs
  isplitl []
  · unfold srvReqLogLb; rw [hr]; iexact HL
  ipureintro; exact ⟨Hd.1, Hu, Hd.2⟩

theorem etcdAuthQuerySpecV_Datt [NetProtoGS] {ReqC RespC : Type} (R : AuthQueryRpc ReqC RespC) (eps : List GoString)
    (Γ : DistView) (γR : ServerRaftNames) (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd)
    (ho : outTokOk P om) (conn : Loc) (md : GrpcMd) (m : ReqC) (L₀ : List EntryModel) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ⊢
      etcdAuthQuerySpecV R Γ md m
        (fun c => iprop(|={⊤}=> ∀ mid : w64, servedBy eps Γ mid -∗
          authAnsweredD eps Γ γR P (R.q m) (R.ans m c) L₀)) Ψe := by
  unfold etcdAuthQuerySpecV
  iintro ⟨#HΨe, #Ha, #HL₀⟩
  isplitr
  · iexact HΨe
  iexists L₀
  isplitl []
  · rw [← hr]; iunfold srvReqLogLb at HL₀; iexact HL₀
  iintro %c #Hr
  iunfold attTokV at Ha
  imod (tokAttV_of_attempt conn Γ.cl P om md ⊤ (fun _ _ => CoPset.mem_full)) $$ [Ha] with #Ht
  · iexact Ha
  imodintro
  iintro %mid Hs
  iapply (authAnsweredD_of_V eps Γ γR hr P om ho mid _ _ _ L₀)
  iframe Hs Ht Hr

/-- **A query's precondition**, for any number of attempts at any of the members `ms`: the lower bound alone. -/
theorem authQuery_attemptPre [NetProtoGS] {Req Rep : ProtoMsg GF} (R : AuthQueryRpc Req.M Rep.M) (Γ : DistView)
    (γR : ServerRaftNames) (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om)
    (conn : Loc) (ms : List (GoString × w64)) (m : Req.M) (L₀ : List EntryModel) :
    attemptTokOk conn (userTokP (GF := GF) Γ.cl P) ∗ srvReqLogLb γR L₀ ∗
        ([∗list] x ∈ ms, etcdAddrAt (Gg := hG.goose_globalGS) x.1 Γ x.2) ⊢
      □ ▷ attemptPre conn om (anySpecMd ms (fun _ => (etcdAuthQuerySpecV R Γ : GrpcSpecMd Req Rep))) m
        (fun c => iprop(|={⊤}=> authAnsweredD (ms.map Prod.fst) Γ γR P (R.q m) (R.ans m c) L₀)) := by
  iintro ⟨#Hat, #HL₀, #Hms⟩ !>
  inext
  iapply (attemptPre_anyR Γ conn P om ms (etcdAuthQuerySpecV R Γ) (etcdAuthQuerySpecV_mono R Γ) m _
    (fun c => iprop(|={⊤}=> ∀ mid : w64, servedBy (ms.map Prod.fst) Γ mid -∗
      authAnsweredD (ms.map Prod.fst) Γ γR P (R.q m) (R.ans m c) L₀)) (fun _ => iprop(True)) iprop(True))
  isplitl []
  · itrivial
  iframe Hat Hms
  isplitl []
  · iintro !> %md #Hmd -
    iapply (etcdAuthQuerySpecV_Datt R (ms.map Prod.fst) Γ γR hr P om ho conn md m L₀ (fun _ => iprop(True)))
    iframe Hmd HL₀
    iintro !> %_; itrivial
  iintro !> %mid %c #Hs H
  imod H with H
  imodintro
  iapply H $$ Hs

end entries

end authon
end etcd_dist
end EtcdGrove
end Perennial
