/- Lean-first (no Rocq counterpart).

**The auth-on view's `KV/Txn` entry** (#84 part 2, AO2 group 2b, `notes/p2-AO.md` §1 and "AO2 group 2b"): the
entry `etcdSvcOn Γ mid` will hold at `/etcdserverpb.KV/Txn` (not yet in `etcdSvc`: AO3), the member's
`client.etcdTxnSpecOnW` text at the view's names, its write arm as `Put`'s (`AuthOnKVW`: the update told C2's grant,
the header bound by `hdrBindV`), its read-only arm's reply the check at the member's auth slot `Γ.au mid` with the
floor of a linearizable read relative to the caller's lower bound `L₀` of the requested log (`authFloorV`, the
view's `authFloorD`), and the published bound at the check's index.

**The member's spec `client.etcdTxnSpecOnW`** (as `client.etcdPutSpecOnW`; `Serve_dist.kvWriteC2_law_holds`,
`AuthOnKVLawsLinked.lean`, gives the member's handler at it): the write arm's update told C2's grant
(`v3rpc.kvOpAuOn`), as `Put`'s. The read-only reply is the member's own (`client.txnAuthOn`): since the ledger's 2026-12-05 strengthening
(coordinator-E, #84 7440891152) `v3rpc.txnAuthed` gives the published bound at the check's index,
`auth.authPubLbM E.authMode m`, as `EtcdServer.Range.spec`'s post does; `Txn_CommitOn_dist`'s post (`authFloorD`)
needs it.

**R3, as a named law** (`authFloorV_M.law`): at a member's read facts (`isServerReadM`), a lower bound `L₀` of the
requested log gives a read index `c` whose floors (`authFloorAt … c m`) are the view's floors above `L₀`. Proved
in `AuthOnFloor.lean` (`authFloorV_M_law_holds`; `etcdTxnSpecVOn_M'` is the server side with it discharged).

Both directions:

- `etcdTxnSpecVOn_M` (server): a caller of the entry meets the member's `client.etcdTxnSpecOnW`, its continuation under
  `|={⊤}=>` (the floor's conversion opens invariants), under `memberWV`, the member's read facts and names tied
  to the view, and `authFloorV_M.law`.
- `etcdTxnSpecVOn_D` (client): `Txn_CommitOn_dist`'s premises and an attempt's token fact give the entry's
  precondition; its reply gives the axiom's post (`txnReadCheckedD` or `writeCheckedD`) at the member that served
  the call.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnKVW
public import Proof.go_etcd_io.etcd.server.v3.auth.WhyDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

section txn
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## The view's vocabulary -/

-- (moved to `SvcOnDefs.lean`, #84 part 2 AO3: the table's entries, heap-free)

/-! ## The entry -/

-- (moved to `SvcOnDefs.lean`, #84 part 2 AO3: the table's entries, heap-free)

/-! ## Server side -/

/-- **R3, the read floor's conversion** (a named law; see the file header): at an auth-on member's read facts,
with its read names tied to the view, a lower bound `L₀` of the requested log gives a read index `c` the member
has committed through, every floor of which is the view's above `L₀`. -/
abbrev authFloorV_M.law : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (Γ : DistView) (mid : w64) (L₀ : List EntryModel),
    E.authMode = .on (Γ.au mid) → kvCongr γr.kv Γ.kv → γr.kv.hist = Γ.kv.hist →
    γr.raft.raft.log = Γ.kv.rlog →
    isServerReadM (GF := GF) true s E γr ∗ monoListLbOwn Γ.kv.rlog L₀ ⊢
      |={⊤}=> ∃ c : w64, committedAtLeast γr c ∗
        □ (∀ m : Nat, authFloorAt (.on (Γ.au mid)) γr c m ={⊤}=∗ authFloorV Γ mid L₀ m)

/-- `infoBoundT` is `hdrBoundT` at a header with the info's user. -/
theorem infoBoundT_eq (T : IProp GF) (M : auth.AuthMode) (tok : Option GoString)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) :
    v3rpc.infoBoundT T M tok info = v3rpc.hdrBoundT T M tok ⟨W64 0, info.Username', W64 0⟩ := rfl

/-- **The per-token R1 of a generation gives the view's binding of a principal the generation bound** (for the
generation's Watch bridge, #92 7728983590): the TLS disjunct refuted, an index-0 token by its shape, a positive one by
`R1Upd` under an update at a mask holding `tokCmtN`. -/
theorem infoBindV_of_R1Upd (T : IProp GF) (γa : auth.AuthNames) (cl : Option Cluster) (tok : Option GoString)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (E : CoPset) (hE : (↑tokCmtN : CoPset) ⊆ E) :
    □ (T -∗ False) ∗ R1Upd γa cl ∗ v3rpc.infoBoundT T (.on γa) tok info ⊢ |={E}=> infoBindV cl tok info := by
  rw [infoBoundT_eq]
  exact hdrBindV_of_R1Upd T γa cl tok ⟨W64 0, info.Username', W64 0⟩ E hE

/-- `txnReplied` gives `txnStOkVOn` (`txnAns_st`'s argument, the revision's lower bound left out), whose results are
the run's: for a read-only transaction whose gets name no revision (`txnModelIn`). -/
theorem txnReplied_stOn (hrb : receiptBound GF ≤ 2 ^ 62) (E : apply.AEnv GF) (γw γr : ReadNames) (c : w64)
    (F : mvcc.Log) (t : TxnModel) (Q : KVState → IProp GF) (cid mid : w64) (m : TxnRespM)
    (γk : KVNames) (hk : kvSame γr.kv γk) (hin : txn.txnReadonly t = true → txnModelIn t) :
    txnReplied E γw γr c F t Q cid mid m ⊢ txnStOkVOn γk t Q m := by
  unfold txnStOkVOn
  iintro H
  unfold txnReplied
  cases hro : txn.txnReadonly t
  · -- writing
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases H with ⟨%tw, %hm, %rq', %t', %y, %y', %l, %skip, %Hp, #Hc, -, -, %Hk, ⟨%lt, %Hlease, HQ⟩⟩
    ihave %Hl0 := srvLogCert_logOk _ _ hrb $$ Hc
    have Hl := And.intro Hl0.1 (And.intro Hl0.2.1 (And.intro Hl0.2.2 Hk))
    obtain ⟨htw, hw, ht', Hz, hst, hrev, -, -, -, hlen, hb4, hok, hrel, hsk⟩ := Hp
    have hlog := kvs_txn_applied_log _ _ hm rq' y y' l skip hw ht' hst
    have hlease := kvs_txn_applied_leases tw _ hm rq' y y' l skip lt.ids hw ht' hst Hlease.2
    have ht : t' = t := Hz
    subst ht hsk
    have hne : y.log ≠ [] := by intro he; rw [he] at hlen; simp at hlen
    have hr : ((kvStateOf y.log lt).rev + 1 : Nat) = y.log.length := kvStateOf_rev_succ _ hlen
    have hs := kvStateOf_kvs y.log (lt := lt)
    iexists kvStateOf y.log lt
    iframe HQ
    ipureintro
    rw [hr, hs]
    refine ⟨hok, hrel, ?_, ?_, kvLogOk_of_step hst hlen Hl,
      fun _ => ⟨?_, hlease⟩⟩
    · rw [hrev, ← hs, kvStateOf_commit_rev _ _ hlen]
    · unfold kvRevFits; rw [kvStateOf_rev]; omega
    · refine kvLogOk_commit _ ?_ hne Hl
      rw [hlog]; try exact List.prefix_refl _
  · -- read-only
    simp only [↓reduceIte]
    icases H with ⟨%log, #Hc, %Hk, %Hp, HQ⟩
    ihave ⟨%lt, HQ⟩ := rangeReplyOk_state γr γk hk c (txn.txnServedLocally t) log Q $$ HQ
    ihave %Hl := srvLogCert_logOk _ _ hrb $$ Hc
    obtain ⟨hlen, hb3, -, hrev, -, -, hok, hrel, -⟩ := Hp
    rw [txn.logRes_latest log t fun _ o ho => by
      rw [hin hro o (by unfold TxnModel.branch at ho; split at ho <;> simp [ho])]
      decide] at hrel
    have hr : ((kvStateOf log lt).rev + 1 : Nat) = log.length := kvStateOf_rev_succ _ hlen
    have hs := kvStateOf_kvs log (lt := lt)
    iexists kvStateOf log lt
    iframe HQ
    ipureintro
    rw [hr, hs]
    refine ⟨hok, hrel, ?_, ?_, kvLogOk_of log Hl.1 Hl.2.2 Hl.2.1
      (by intro he; rw [he] at hlen; simp at hlen) Hk, fun h => by cases h⟩
    · rw [hrev, kvStateOf_rev]
      congr 1
      omega
    · unfold kvRevFits; rw [kvStateOf_rev]; omega

/-- **The entry's write update meets the member's**, at the member's names tied to the view. -/
theorem kvAu1G_txnGrant_M (ρ : ReqNames) (Γ : DistView)
    (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist)
    (tok : Option GoString) (t : TxnModel) (L₀ : List EntryModel) (Q : KVState → IProp GF) :
    kvAu1G Γ.kv (kvOpStep (.txn t)) (txnGrantG Γ.kv (hdrBindV Γ.cl tok) t L₀) Q ⊢
      kvAu1G ρ.kv (kvOpStep (.txn t)) (txnGrantG ρ.kv (hdrBindV Γ.cl tok) t L₀) Q := by
  rw [kvAu1G_kvCongr hk]
  refine kvAu1G_mono Γ.kv _ _ _ Q (fun σ => ?_)
  unfold txnGrantG
  iintro ⟨%tw, %htw, #Hg⟩
  iexists tw
  isplitr
  · ipureintro; exact htw
  rw [writeGrantG_kvCongr hk hh]; iexact Hg

/-- **A member's read-only checks give the view's**, after the floor's conversion. -/
theorem txnAuthedV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (γr : ReadNames) (Γ : DistView)
    (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (c : w64) (n : Nat) (L₀ : List EntryModel)
    (tok : Option GoString) (t : TxnModel) :
    memberWV T Γ mid ∗
        □ (∀ m : Nat, authFloorAt (.on (Γ.au mid)) γr c m ={⊤}=∗ authFloorV Γ mid L₀ m) ∗
        v3rpc.txnAuthed T E γr c n tok t ⊢
      |={⊤}=> txnAuthedV Γ mid L₀ tok t := by
  unfold v3rpc.txnAuthed txnAuthedV
  rw [hM]
  iintro ⟨#HM, #HF, %info, %m, -, #Hc, #Hb, #Hp, Hf⟩
  icases HM with ⟨#HT, #HR⟩
  imod infoBindV_of_R1Upd T (Γ.au mid) Γ.cl tok info ⊤ CoPset.subseteq_top $$ [$HT $HR $Hb] with #Hb'
  cases hs : txn.txnServedLocally t
  · simp only [Bool.false_eq_true, ↓reduceIte]
    imod HF $$ Hf with #Hf'
    imodintro
    iexists info, m
    iframe Hc Hb' Hp Hf'
  · simp only [↓reduceIte]
    imodintro
    iexists info, m
    iframe Hc Hb' Hp

/-- **A member's transaction facts give the view's.** -/
theorem txnAuthVOn_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (Γ : DistView) (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (c : w64) (n : Nat)
    (L₀ : List EntryModel) (tok : Option GoString) (t : TxnModel) :
    memberWV T Γ mid ∗
        □ (∀ m : Nat, authFloorAt (.on (Γ.au mid)) γr c m ={⊤}=∗ authFloorV Γ mid L₀ m) ∗
        client.txnAuthOn T E ρ γr c n tok t ⊢
      |={⊤}=> txnAuthVOn Γ mid L₀ tok t := by
  unfold client.txnAuthOn txnAuthVOn
  cases hro : txn.txnReadonly t
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨#HM, -, %tw, %htw, #Hg⟩
    imod writeGrantVOn_M T E ρ Γ mid hM hk tok (irrTxn tw) $$ [$HM $Hg] with Hg'
    imodintro
    iexists tw; iframe Hg'; ipureintro; exact htw
  · simp only [↓reduceIte]
    exact txnAuthedV_M T E γr Γ mid hM c n L₀ tok t

/-- **Server side of `Txn`**: a caller of the entry meets the member's `client.etcdTxnSpecOnW` (after an update), its
continuation under `|={⊤}=>`. -/
theorem etcdTxnSpecVOn_M (hrb : receiptBound GF ≤ 2 ^ 62) (HF : authFloorV_M.law (GF := GF))
    (T : IProp GF) [Persistent T] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (cid mid : w64)
    (Γ : DistView) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist)
    (hr : ρ.raft.raft.log = Γ.kv.rlog) (hkr : kvCongr γr.kv Γ.kv) (hhr : γr.kv.hist = Γ.kv.hist)
    (hrr : γr.raft.raft.log = Γ.kv.rlog) :
    ∀ md t Φ Ψe, memberWV T Γ mid ∗ isServerReadM true s E γr ∗ etcdTxnSpecVOn Γ mid md t Φ Ψe ⊢
      |={⊤}=> client.etcdTxnSpecOnW T E ρ γr cid mid md t (fun m => iprop(|={⊤}=> Φ m)) Ψe := by
  intro md t Φ Ψe
  unfold etcdTxnSpecVOn client.etcdTxnSpecOnW
  iintro ⟨#HM, #Hrd, #HΨe, %Hin, %Q, %L₀, #HL0, Hau, Hk⟩
  imod (HF s E γr Γ mid L₀ hM hkr hhr hrr) $$ [Hrd HL0] with ⟨%c, #Hc, #HFl⟩
  · iframe Hrd HL0
  imod (srvStart_free (GF := GF) E ρ.rd) with ⟨-, #HF0⟩
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hn
  imodintro
  isplitr
  · iexact HΨe
  iexists Q
  isplitl [Hau]
  · icases Hau with (%H | ⟨%H, #Ha⟩ | ⟨%H, Ha⟩)
    · ileft; ipureintro; exact H
    · iright; ileft
      isplitr
      · ipureintro; exact H
      rw [kvReadAu_names γr.kv Γ.kv hkr.1]; iexact Ha
    · iright; iright
      isplitr
      · ipureintro; rw [hk.2.2.2.2.2.2.2.2.1]; exact H
      unfold v3rpc.kvOpAuOn
      iexists (hdrBindV Γ.cl (auth.mdTokenOf md))
      isplitr
      · iapply hdrBindV_conv_of_R1Upd T E.authMode (Γ.au mid) hM Γ.cl _ $$ HM
      iexists L₀
      isplitr
      · unfold srvReqLogLb; rw [hr]; iexact HL0
      ihave Hgr := kvAu1G_txnGrant_M ρ Γ hk hh (auth.mdTokenOf md) t L₀ Q $$ Ha
      iExactEq Hgr; rfl
  iexists c, [], 0
  iframe Hc HF0 Hn
  iintro %m Hm Ha
  ihave Hs := txnReplied_stOn hrb _ _ _ _ _ _ _ _ _ _ Γ.kv (kvSame_of_kvCongr hkr) Hin $$ Hm
  imod (txnAuthVOn_M T E ρ γr Γ mid hM hk c 0 L₀ _ t) $$ [HM HFl Ha] with Ha'
  · iframe HM HFl Ha
  imodintro
  iapply Hk $$ Hs Ha'

/-! ## Client side -/

/-- **The `authd` transaction post at member `mid`**, for `Txn_CommitOn_dist`'s caller update `Q`. -/
def txnPostD [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames) (P : Option GoString)
    (L₀ : List EntryModel) (t : TxnModel) (Q : KVState → IProp GF) (mid : w64) (m : TxnRespM) : IProp GF :=
  iprop(servedBy eps Γ mid -∗ ∃ σ : KVState,
    (if txn.txnReadonly t then iprop(□ Q σ) else Q σ) ∗
    ⌜m.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).1 ∧
      opRespsRel false (t.branch m.succeeded)
        (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.2 m.resps ∧
      m.hdr.revision = W64 ((if txn.txnReadonly t then σ.rev else
        (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1).rev : Nat) : Int) ∧
      kvRevFits σ.rev ∧ kvLogOk σ ∧
      (txn.txnReadonly t = false →
        kvLogOk (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1) ∧
        txn.PathsLeaseOk σ.kvs σ.leases.ids (t.branch (txn.txnOk σ.kvs t)))⌝ ∗
    (if txn.txnReadonly t then txnReadCheckedD eps Γ γR P L₀ t
    else iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗ writeCheckedD eps Γ γR P (irrTxn tw) L₀)))

/-- **The told grant of a writing transaction, in the client's terms** (`grantD_of_V` per wire transaction). -/
theorem txnGrantD_of_V (Γ : DistView) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om)
    (tok : Option GoString) (t : TxnModel) (L₀ : List EntryModel) (σ : KVState) :
    tokAttV (GF := GF) Γ.cl P om tok ∗ txnGrantG Γ.kv (hdrBindV Γ.cl tok) t L₀ σ ⊢
      opGrantD Γ.kv P (.txn t) L₀ σ ∗ txnGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) t L₀ σ := by
  simp only [opGrantD, txnGrantG]
  iintro ⟨#Ha, %tw, %htw, #Hg⟩
  ihave ⟨Hg1, #Hg2⟩ := grantD_of_V Γ P om ho tok (irrTxn tw) L₀ σ $$ [Ha Hg]
  · iframe Ha Hg
  isplitl [Hg1]
  · iexists tw; iframe Hg1; ipureintro; exact htw
  · iexists tw; iframe Hg2; ipureintro; exact htw

/-- **The view's read floor and published bound are `authd`'s** (`authFloorD`), at a requested log named as the
view's. -/
theorem authFloorD_of_V (Γ : DistView) (γR : ServerRaftNames) (hr : γR.raft.log = Γ.kv.rlog) (mid : w64)
    (L₀ : List EntryModel) (m : Nat) :
    auth.authPubLbM (.on (Γ.au mid)) m ∗ authFloorV Γ mid L₀ m ⊢ authFloorD (GF := GF) Γ γR mid L₀ m := by
  unfold authFloorV authFloorD srvReqLogLb
  rw [hr]

/-- **Client side of `Txn`**: `Txn_CommitOn_dist`'s premises (the transaction `t` its wire model) and an
attempt's token fact give the entry's precondition at any member `mid`; its reply gives the axiom's post there. -/
theorem etcdTxnSpecVOn_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (mid : w64)
    (md : GrpcMd) (t : TxnModel) (L₀ : List EntryModel) (Q : KVState → IProp GF) (Ψe : GoString → IProp GF)
    (hin : txnModelIn t) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.cl P om (auth.mdTokenOf md) ∗ srvReqLogLb γR L₀ ∗
        ((⌜txn.txnReadonly t = true ∧ txn.txnServedLocally t = false⌝ ∗ kvReadAu Γ.kv Q) ∨
          (⌜txn.txnReadonly t = false ∧ (txn.txnPlain t ∨ (Γ.kv.lm = .revocable ∧ txnPlainL t)) ∧
              txnNoZeroEnd t⌝ ∗
            writeAuD Γ.kv P (.txn t) L₀ Q)) ⊢
      etcdTxnSpecVOn Γ mid md t (txnPostD eps Γ γR P L₀ t Q mid) Ψe := by
  unfold etcdTxnSpecVOn
  iintro ⟨#HΨe, #Ha, #HL0, Hu⟩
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
      · ipureintro; exact ⟨Hw.1, Hw.2.1⟩
      iunfold writeAuD at Hau
      icases Hau with #Hau
      iapply (kvAu1G_stash Γ.kv _ _ _ Q _ _ (fun σ => txnGrantD_of_V Γ P om ho _ t L₀ σ))
      iframe Ha Hau
    iintro %m Hm -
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

end txn

end authon
end etcd_dist
end EtcdGrove
end Perennial
