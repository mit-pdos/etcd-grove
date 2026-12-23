/- Lean-first (no Rocq counterpart).

**The auth-on dist clients' `Range` and `Txn` entries at an attempt** (#92 authd G1, 2026-12-10; `AuthOnClient.lean`'s
design): `etcdRangeSpecVOn_D`/`etcdTxnSpecVOn_D` with the attempt's token fact taken from the attempt (`attTokV`), not
given.

* The read's token fact is used in the reply's continuation (`userOk_of_bindV`), so the continuation is stated under
  `|={⊤}=>` (design (b)): `tokAttV_of_attempt` runs there, and the caller eliminates the update after the call.
* A writing transaction's is used in its atomic update (design (a), as `kvAu1G_of_Datt`): `kvAu1G_txn_of_Datt`.
* Both entries are monotone in their reply (`postMonoMd`), for `attemptPre_any`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnRange

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

section client
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `Range`'s entry is monotone in its reply. -/
theorem etcdRangeSpecVOn_mono (Γ : DistView) (mid : w64) :
    postMonoMd (Req := pbRangeRequest) (Rep := pbRangeResponse) (etcdRangeSpecVOn (GF := GF) Γ mid) := by
  intro md o Φ Φ' Ψe
  unfold etcdRangeSpecVOn
  iintro ⟨⟨%Q, %L₀, HL, #HΨ, Hu, Hk⟩, #Hw⟩
  iexists Q, L₀
  iframe HL HΨ Hu
  iintro %r H1 H2
  ihave Hr := Hk $$ H1 H2
  ispecialize Hw $$ %r Hr
  iexact Hw

/-- `Txn`'s entry is monotone in its reply. -/
theorem etcdTxnSpecVOn_mono (Γ : DistView) (mid : w64) :
    postMonoMd (Req := pbTxnRequest) (Rep := pbTxnResponse) (etcdTxnSpecVOn (GF := GF) Γ mid) := by
  intro md t Φ Φ' Ψe
  unfold etcdTxnSpecVOn
  iintro ⟨⟨#HΨ, %Hin, %Q, %L₀, HL, Hu, Hk⟩, #Hw⟩
  isplitr
  · iexact HΨ
  isplitr
  · ipureintro; exact Hin
  iexists Q, L₀
  iframe HL Hu
  iintro %r H1 H2
  ihave Hr := Hk $$ H1 H2
  ispecialize Hw $$ %r Hr
  iexact Hw

/-- **`etcdRangeSpecVOn_D` at an attempt**: the token fact from the attempt (`attTokV`), in the reply's
continuation, which is under `|={⊤}=>`. -/
theorem etcdRangeSpecVOn_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (mid : w64) (md : GrpcMd) (o : OpFull) (hser : o.base.serializable = false) (L₀ : List EntryModel)
    (Q : KVState → IProp GF) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗ (⌜Q = fun _ => iprop(True)⌝ ∨ kvReadAu Γ.kv Q) ⊢
      etcdRangeSpecVOn Γ mid md o (fun m => iprop(|={⊤}=> rangePostD eps Γ γR P L₀ o Q mid m))
        (refusedΨ Γ γR P L₀ [(o.key, o.base.rangeEnd, .read)] True) := by
  unfold etcdRangeSpecVOn
  iintro ⟨#Hat, #HL0, Hu⟩
  iexists Q, L₀
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL0; iexact HL0
  isplitr
  · iintro !> %d Hw
    iapply (refusedΨ_of_V Γ γR hr P om ho conn md L₀ _ _ d)
    iframe Hat
    iintro -
    iapply Hw; ipureintro; exact hser
  isplitl [Hu]
  · icases Hu with (%H | #Hau)
    · ileft; ipureintro; exact H
    · iright
      isplitr
      · ipureintro; exact hser
      iexact Hau
  iintro %m Hm Hc
  iunfold attTokV at Hat
  imod (tokAttV_of_attempt conn Γ.cl P om md ⊤ (fun _ _ => CoPset.mem_full)) $$ Hat with #Ha
  imodintro
  unfold rangePostD rangeStOkV rangeAuthedV readPermV
  rw [hser]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hs
  icases Hm with ⟨%σ, #HQ, %Hp⟩
  icases Hc with ⟨%info, %m', #Hcl, #Hb, #Hpub, #Hf, %e, %L, %HL, #HLl⟩
  iexists σ
  iframe HQ
  isplitr
  · ipureintro; exact ⟨Hp.1, Hp.2.1, Hp.2.2.2.1, Hp.2.2.2.2⟩
  ihave %Hu : iprop(⌜userOk P info.Username'⌝) $$ [Ha Hb]
  · iapply (userOk_of_bindV Γ.cl P om ho _ ⟨W64 0, info.Username', W64 0⟩)
    iframe Ha
    iunfold infoBindV at Hb
    iexact Hb
  unfold readCheckedD
  iexists mid, info, m', L
  iframe Hs Hcl
  isplitr
  · ipureintro
    exact ⟨Hu, info.Username', e, uint.nat info.Revision', Hu, HL.1, HL.2.1, HL.2.2⟩
  isplitr
  · unfold srvReqLogLb; rw [hr]; iexact HLl
  iapply (authFloorD_of_V Γ γR hr mid L₀ m')
  iframe Hpub Hf

/-- **A writing transaction's update at an attempt** (as `kvAu1G_of_Datt`, `txnGrantD_of_V`). -/
theorem kvAu1G_txn_of_Datt (Γ : DistView) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om)
    (conn : Loc) (md : GrpcMd) (f : KVState → KVState) (t : TxnModel) (L₀ : List EntryModel)
    (Q : KVState → IProp GF) :
    attTokV (GF := GF) conn Γ.cl P om md ∗ kvAu1G Γ.kv f (opGrantD Γ.kv P (.txn t) L₀) Q ⊢
      kvAu1G Γ.kv f (txnGrantG Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) t L₀)
        (fun σ => iprop(Q σ ∗ txnGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) t L₀ σ)) :=
  kvAu1G_stash_upd Γ.kv f _ _ Q _ _ (tokAttV Γ.cl P om (auth.mdTokenOf md))
    (by unfold attTokV; exact tokAttV_of_attempt conn Γ.cl P om md _ grpcConnN_kvAuM)
    (fun σ => txnGrantD_of_V Γ P om ho _ t L₀ σ)

/-- **`etcdTxnSpecVOn_D` at an attempt**: the token fact from the attempt (`attTokV`), in a writing
transaction's update (`kvAu1G_txn_of_Datt`) and in a read-only one's reply continuation, which is under
`|={⊤}=>`. -/
theorem etcdTxnSpecVOn_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (mid : w64) (md : GrpcMd) (t : TxnModel) (L₀ : List EntryModel) (Q : KVState → IProp GF)
    (Ψe : GoString → IProp GF) (hin : txnModelIn t) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        ((⌜txn.txnReadonly t = true ∧ txn.txnServedLocally t = false⌝ ∗ kvReadAu Γ.kv Q) ∨
          (⌜txn.txnReadonly t = false ∧ (txn.txnPlain t ∨ (Γ.kv.lm = .revocable ∧ txnPlainL t)) ∧
              txnNoZeroEnd t ∧ txnNestOk t⌝ ∗
            writeAuD Γ.kv P (.txn t) L₀ Q)) ⊢
      etcdTxnSpecVOn Γ mid md t (fun m => iprop(|={⊤}=> txnPostD eps Γ γR P L₀ t Q mid m)) Ψe := by
  unfold etcdTxnSpecVOn
  iintro ⟨#HΨe, #Hat, #HL0, Hu⟩
  isplitr
  · iexact HΨe
  isplitr
  · ipureintro; exact fun _ => hin
  icases Hu with (⟨%Hro, #Hau⟩ | ⟨%Hw, Hau⟩)
  · -- read-only, linearizable
    iexists Q, L₀
    isplitr
    · rw [← hr]; iunfold srvReqLogLb at HL0; iexact HL0
    isplitr
    · iright; ileft
      isplitr
      · ipureintro; exact Hro
      iexact Hau
    iintro %m Hm Hc
    iunfold attTokV at Hat
    imod (tokAttV_of_attempt conn Γ.cl P om md ⊤ (fun _ _ => CoPset.mem_full)) $$ Hat with #Ha
    imodintro
    unfold txnPostD txnStOkVOn txnAuthVOn txnAuthedV
    rw [Hro.1, Hro.2]
    simp only [↓reduceIte, Bool.false_eq_true]
    iintro Hs
    icases Hm with ⟨%σ, #HQ, %Hp⟩
    icases Hc with ⟨%info, %m', #Hcl, #Hb, #Hpub, #Hf⟩
    iexists σ
    iframe HQ
    isplitr
    · ipureintro; exact Hp
    ihave %Hu : iprop(⌜userOk P info.Username'⌝) $$ [Ha Hb]
    · iapply (userOk_of_bindV Γ.cl P om ho _ ⟨W64 0, info.Username', W64 0⟩)
      iframe Ha
      iunfold infoBindV at Hb
      iexact Hb
    unfold txnReadCheckedD
    iexists mid, info, m'
    iframe Hs Hcl
    isplitr
    · ipureintro; exact Hu
    iapply (authFloorD_of_V Γ γR hr mid L₀ m')
    iframe Hpub Hf
  · -- writing
    iexists (fun σ => iprop(Q σ ∗ txnGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) t L₀ σ)), L₀
    isplitr
    · rw [← hr]; iunfold srvReqLogLb at HL0; iexact HL0
    isplitl [Hau]
    · iright; iright
      isplitr
      · ipureintro; exact ⟨Hw.1, Hw.2.1, Hw.2.2.2⟩
      iunfold writeAuD at Hau
      icases Hau with #Hau
      iapply (kvAu1G_txn_of_Datt Γ P om ho conn md _ t L₀ Q)
      iframe Hat Hau
    iintro %m Hm -
    imodintro
    unfold txnPostD txnStOkVOn
    rw [Hw.1]
    simp only [↓reduceIte, Bool.false_eq_true]
    iintro Hs
    icases Hm with ⟨%σ, ⟨HQ, #Hg⟩, %Hp⟩
    iexists σ
    iframe HQ
    isplitr
    · ipureintro; exact Hp
    unfold txnGrantG
    icases Hg with ⟨%tw, %htw, #Hg⟩
    iexists tw
    isplitr
    · ipureintro; exact htw
    iapply (writeCheckedD_of_GL eps Γ γR hr P _ L₀ σ mid)
    iframe Hs Hg

/-- `Txn_CommitOn_dist`'s update premise, as stated, is `etcdTxnSpecVOn_Datt`'s (persistently). -/
theorem txnOnAu_datt (γk : KVNames) (P : Option GoString) (t : TxnModel) (L₀ : List EntryModel)
    (Q : KVState → IProp GF) :
    ((⌜txn.txnReadonly t = true ∧ txn.txnServedLocally t = false⌝ ∗
        □ AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γk σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ∨
      (⌜txn.txnReadonly t = false ∧ (txn.txnPlain t ∨ (γk.lm = .revocable ∧ txnPlainL t)) ∧
          txnNoZeroEnd t ∧ txnNestOk t⌝ ∗
        writeAuD γk P (.txn t) L₀ Q) : IProp GF) ⊢
      □ ((⌜txn.txnReadonly t = true ∧ txn.txnServedLocally t = false⌝ ∗ kvReadAu γk Q) ∨
        (⌜txn.txnReadonly t = false ∧ (txn.txnPlain t ∨ (γk.lm = .revocable ∧ txnPlainL t)) ∧
            txnNoZeroEnd t ∧ txnNestOk t⌝ ∗
          writeAuD γk P (.txn t) L₀ Q)) := by
  iintro (⟨%h, #H⟩ | ⟨%h, #H⟩)
  · imodintro
    ileft
    isplitr
    · ipureintro; exact h
    unfold kvReadAu kvAu
    iexact H
  · imodintro
    iright
    isplitr
    · ipureintro; exact h
    iexact H

end client

end authon
end etcd_dist
end EtcdGrove
end Perennial
