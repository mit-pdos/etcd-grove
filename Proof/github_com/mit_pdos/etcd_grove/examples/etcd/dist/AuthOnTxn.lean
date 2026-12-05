/- Lean-first (no Rocq counterpart).

**The auth-on view's `KV/Txn` entry** (#84 part 2, AO2 group 2b, `notes/p2-AO.md` §1 and "AO2 group 2b"): the
entry `etcdSvcOn Γ mid` will hold at `/etcdserverpb.KV/Txn` (not yet in `etcdSvc`: AO3), the member's
`client.etcdTxnSpecOnW` text at the view's names, its write arm as `Put`'s (`AuthOnKVW`: the update told C2's grant,
the header bound by `hdrBindV`), its read-only arm's reply the check at the member's auth slot `Γ.au mid` with the
floor of a linearizable read relative to the caller's lower bound `L₀` of the requested log (`authFloorV`, the
view's `authFloorD`), and the published bound at the check's index.

**Two strengthenings of the member's spec, in its C2 form `etcdTxnSpecOnWL`** (as `etcdPutSpecOnWL`; the named law
`Serve_dist.kvWriteC2.law` takes them, `AuthOnKVLaws.lean`):

- the write arm's update told C2's grant (`kvOpAuOnL`), as `Put`'s;
- the read-only reply's checks also give the published bound at the check's index, `auth.authPubLbM E.authMode m`
  (`txnAuthedL`), as `EtcdServer.Range.spec`'s post does (`Spec/…/EtcdServer__Range.lean:72`) and
  `EtcdServer.Txn.spec`'s does not, although its proof holds it (`EtcdServer__Txn.lean`, the `wp_join`'s
  `□ (∃ nA, ⌜n ≤ nA⌝ ∗ auth.authPubLbM (.on γa) nA ∗ …)`). `Txn_CommitOn_dist`'s post (`authFloorD`) needs it. A
  `Spec/` strengthening, proposed in the ledger (`notes/specs-only/ledger.md`), not applied here.

**R3, as a named law** (`authFloorV_M.law`): at a member's read facts (`isServerReadM`), a lower bound `L₀` of the
requested log gives a read index `c` whose floors (`authFloorAt … c m`) are the view's floors above `L₀`. Its proof
(the tie's read law across a later admin entry, `authStateAt_setup`'s argument without a frozen history) is the
group's remaining work.

Both directions:

- `etcdTxnSpecVOn_M` (server): a caller of the entry meets the member's `etcdTxnSpecOnWL`, its continuation under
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

/-! ## The member's spec, strengthened -/

/-- **A read-only transaction's checks with the published bound** (`v3rpc.txnAuthed` and
`auth.authPubLbM E.authMode m`, as `EtcdServer.Range.spec`'s post). -/
def txnAuthedL (T : IProp GF) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (n : Nat)
    (tok : Option GoString) (t : TxnModel) : IProp GF :=
  iprop(∃ (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (m : Nat), ⌜n ≤ m⌝ ∗
    txnClassFrom E.authMode m info t ∗ v3rpc.infoBoundT T E.authMode tok info ∗ auth.authPubLbM E.authMode m ∗
    (if txn.txnSerializable t then iprop(True) else authFloorAt E.authMode γr c m))

/-- `client.txnAuthOn` with `txnAuthedL`. -/
def txnAuthOnL (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (c : w64) (n : Nat)
    (tok : Option GoString) (t : TxnModel) : IProp GF :=
  if txn.txnReadonly t then txnAuthedL T E γr c n tok t
  else iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗ v3rpc.writeGrantOn T E ρ tok (irrTxn tw))

/-- **etcd's `Txn` with auth on, strengthened** (`client.etcdTxnSpecOnW`: the write arm's update `kvOpAuOnL`, the
reply's facts `txnAuthOnL`). -/
def etcdTxnSpecOnWL (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (cid mid : w64) :
    GrpcMd → TxnModel → (TxnRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (t : TxnModel) (Φ : TxnRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ⌜txn.txnReadonly t = true → txnModelIn t⌝ ∗
      ∃ Q : KVState → IProp GF,
      (⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
        (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗ kvReadAu γr.kv Q) ∨
        (⌜txn.txnReadonly t = false ∧ (txn.txnPlain t ∨ (ρ.kv.lm = .revocable ∧ txnPlainL t)) ∧
            txnNestOk t⌝ ∗
          kvOpAuOnL T E ρ (auth.mdTokenOf md) (.txn t) Q)) ∗
      ∃ (c : w64) (F : mvcc.Log) (n : Nat), committedAtLeast γr c ∗
      srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode n ∗
      ∀ m : TxnRespM, txnReplied E ρ.rd γr c F t Q cid mid m -∗
        txnAuthOnL T E ρ γr c n (auth.mdTokenOf md) t -∗ Φ m)

/-- `etcdTxnSpecOnWL` at the messages' models (what a run contract holds). -/
def etcdTxnSpecOnL (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbTxnRequest pbTxnResponse :=
  etcdTxnSpecOnWL T E ρ γr cid mid

/-! ## The view's vocabulary -/

/-- **An auth info's user at the view** (`hdrBindV` at a header with the info's user; `v3rpc.infoBoundT` is
`v3rpc.hdrBoundT` there, `infoBoundT_eq`). -/
def infoBindV (γl : GName) (tok : Option GoString) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) :
    IProp GF :=
  hdrBindV γl tok ⟨W64 0, info.Username', W64 0⟩

instance infoBindV_persistent (γl : GName) (tok : Option GoString)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) : Persistent (infoBindV (GF := GF) γl tok info) := by
  unfold infoBindV; infer_instance

/-- **A linearizable read's floor at the view, above the caller's `L₀`** (`authFloorD` without its published
bound, the requested log's name `Γ.kv.rlog` in place of a member's `ServerRaftNames`). -/
def authFloorV (Γ : DistView) (mid : w64) (L₀ : List EntryModel) (m : Nat) : IProp GF :=
  iprop(∃ (L : List EntryModel) (i : Nat), ⌜L₀ <+: L ∧ i ≤ m⌝ ∗
    monoListLbOwn Γ.kv.rlog L ∗ auth.authStateAt (Γ.au mid) i (kvAuth Γ.kv L) ∗
    □ (∀ (E' : CoPset) (j : Nat) (st : auth.AuthState), ⌜authTieReadMask ⊆ E' ∧ i ≤ j⌝ -∗
      auth.authStateAt (Γ.au mid) j st ={E'}=∗
      ∃ L' : List EntryModel, ⌜L₀ <+: L' ∧ st = kvAuth Γ.kv L'⌝ ∗ monoListLbOwn Γ.kv.rlog L'))

instance authFloorV_persistent (Γ : DistView) (mid : w64) (L₀ : List EntryModel) (m : Nat) :
    Persistent (authFloorV (GF := GF) Γ mid L₀ m) := by
  unfold authFloorV; infer_instance

/-- **A read-only transaction's checks at the view** (`txnAuthedL` at member `mid`'s auth slot, the info's user
bound by `infoBindV`, the floor above `L₀`). -/
def txnAuthedV (Γ : DistView) (mid : w64) (L₀ : List EntryModel) (tok : Option GoString) (t : TxnModel) :
    IProp GF :=
  iprop(∃ (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (m : Nat),
    txnClassFrom (.on (Γ.au mid)) m info t ∗ infoBindV Γ.kv.rlog tok info ∗
    auth.authPubLbM (.on (Γ.au mid)) m ∗
    (if txn.txnSerializable t then iprop(True) else authFloorV Γ mid L₀ m))

/-- **A transaction's auth facts at the view**: a read-only one's checks, a writing one's grant. -/
def txnAuthVOn (Γ : DistView) (mid : w64) (L₀ : List EntryModel) (tok : Option GoString) (t : TxnModel) :
    IProp GF :=
  if txn.txnReadonly t then txnAuthedV Γ mid L₀ tok t
  else iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗ writeGrantVOn Γ.kv.rlog Γ.kv tok (irrTxn tw))

/-- **A `Txn`'s reply at the view** (`txnStOkV` without the writing case's revision lower bound, which the
auth-on member does not give). -/
def txnStOkVOn (t : TxnModel) (Q : KVState → IProp GF) (m : TxnRespM) : IProp GF :=
  iprop(∃ σ : KVState,
    (if txn.txnReadonly t then
      (if txn.txnSerializable t then iprop(True) else iprop(□ Q σ)) else Q σ) ∗
    ⌜m.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).1 ∧
      opRespsRel false (t.branch m.succeeded)
        (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.2 m.resps ∧
      m.hdr.revision = W64 ((if txn.txnReadonly t then σ.rev else
        (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1).rev : Nat) : Int) ∧
      kvRevFits σ.rev ∧ kvLogOk σ ∧
      (txn.txnReadonly t = false →
        kvLogOk (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1))⌝)

/-- The told grant of a writing transaction at the view, for the header binding `Gb`. -/
def txnGrantGL (γk : KVNames) (Gb : apply.HeaderModel → IProp GF) (t : TxnModel) (L₀ : List EntryModel)
    (σ : KVState) : IProp GF :=
  iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗ writeGrantGL γk Gb (irrTxn tw) L₀ σ)

instance txnGrantGL_persistent (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    [∀ hm, Persistent (Gb hm)] (t : TxnModel) (L₀ : List EntryModel) (σ : KVState) :
    Persistent (txnGrantGL γk Gb t L₀ σ) := by
  unfold txnGrantGL; infer_instance

/-! ## The entry -/

/-- **The auth-on `KV/Txn` entry of `Γ` at member `mid`** (`client.etcdTxnSpecOnW` at the view; one lower bound
`L₀` of the requested log for the write's C2 grant and the read's floor). -/
def etcdTxnSpecVOn (Γ : DistView) (mid : w64) :
    GrpcMd → TxnModel → (TxnRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (t : TxnModel) (Φ : TxnRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ⌜txn.txnReadonly t = true → txnModelIn t⌝ ∗
      ∃ (Q : KVState → IProp GF) (L₀ : List EntryModel), monoListLbOwn Γ.kv.rlog L₀ ∗
      (⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
        (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗ kvReadAu Γ.kv Q) ∨
        (⌜txn.txnReadonly t = false ∧ (txn.txnPlain t ∨ (Γ.kv.lm = .revocable ∧ txnPlainL t)) ∧
            txnNestOk t⌝ ∗
          kvAu1G Γ.kv (kvOpStep (.txn t)) (txnGrantGL Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md)) t L₀) Q)) ∗
      ∀ m : TxnRespM, txnStOkVOn t Q m -∗ txnAuthVOn Γ mid L₀ (auth.mdTokenOf md) t -∗ Φ m)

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

/-- `txnReplied` gives `txnStOkVOn` (`txnAns_st`'s argument, the revision's lower bound left out). -/
theorem txnReplied_stOn (hrb : receiptBound GF ≤ 2 ^ 62) (E : apply.AEnv GF) (γw γr : ReadNames) (c : w64)
    (F : mvcc.Log) (t : TxnModel) (Q : KVState → IProp GF) (cid mid : w64) (m : TxnRespM) :
    txnReplied E γw γr c F t Q cid mid m ⊢ txnStOkVOn t Q m := by
  unfold txnStOkVOn
  iintro H
  unfold txnReplied
  cases hro : txn.txnReadonly t
  · -- writing
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases H with ⟨%tw, %hm, %rq', %t', %y, %y', %l, %skip, %Hp, #Hc, -, -, %Hk, ⟨%lt, -, HQ⟩⟩
    ihave %Hl0 := srvLogCert_logOk _ _ hrb $$ Hc
    have Hl := And.intro Hl0.1 (And.intro Hl0.2.1 (And.intro Hl0.2.2 Hk))
    obtain ⟨htw, hw, ht', Hz, hst, hrev, -, -, -, hlen, hb4, hok, hrel, hsk⟩ := Hp
    have hlog := kvs_txn_applied_log _ _ hm rq' y y' l skip hw ht' hst
    have ht : t' = t := Hz
    subst ht hsk
    have hne : y.log ≠ [] := by intro he; rw [he] at hlen; simp at hlen
    have hr : ((kvStateOf y.log lt).rev + 1 : Nat) = y.log.length := kvStateOf_rev_succ _ hlen
    have hs := kvStateOf_kvs y.log (lt := lt)
    iexists kvStateOf y.log lt
    iframe HQ
    ipureintro
    rw [hr, hs]
    refine ⟨hok, hrel, ?_, ?_, kvLogOk_of_step hst hlen Hl, fun _ => ?_⟩
    · rw [hrev, ← hs, kvStateOf_commit_rev _ _ hlen]
    · unfold kvRevFits; rw [kvStateOf_rev]; omega
    · refine kvLogOk_commit _ ?_ hne Hl
      rw [hlog]; try exact List.prefix_refl _
  · -- read-only
    simp only [↓reduceIte]
    icases H with ⟨%log, #Hc, %Hk, %Hp, -, HQ⟩
    ihave ⟨%lt, HQ⟩ : iprop(∃ lt : LeaseTable,
        if txn.txnSerializable t then iprop(True) else □ Q (kvStateOf log lt)) $$ [HQ]
    · cases hser : txn.txnSerializable t
      · simp only [Bool.false_eq_true, ↓reduceIte]
        icases HQ with ⟨%lt, -, #HQ⟩; iexists lt; iexact HQ
      · iexists []; simp only [↓reduceIte]; itrivial
    ihave %Hl := srvLogCert_logOk _ _ hrb $$ Hc
    obtain ⟨hlen, hb3, -, hrev, -, -, hok, hrel⟩ := Hp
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

/-- **The entry's write update meets the member's** (C2's form), at the member's names tied to the view. -/
theorem kvAu1G_txnGrant_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView)
    (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist)
    (tok : Option GoString) (t : TxnModel) (L₀ : List EntryModel) (Q : KVState → IProp GF) :
    memberWV T Γ mid ∗ kvAu1G Γ.kv (kvOpStep (.txn t)) (txnGrantGL Γ.kv (hdrBindV Γ.kv.rlog tok) t L₀) Q ⊢
      kvAu1G ρ.kv (kvOpStep (.txn t)) (opGrantTL T E ρ tok (.txn t) L₀) Q := by
  rw [kvAu1G_kvCongr hk]
  refine kvAu1G_mono_with Γ.kv _ _ _ Q _ (fun σ => ?_)
  simp only [opGrantTL, txnGrantGL]
  iintro ⟨#HM, %tw, %htw, #Hg⟩
  iexists tw
  isplitr
  · ipureintro; exact htw
  rw [writeGrantGL_kvCongr hk hh]
  iapply (writeGrantGL_mono_with Γ.kv _ _ (irrTxn tw) L₀ σ _
    (fun hm => hdrBindV_of_T T E.authMode (Γ.au mid) hM Γ.kv.rlog tok hm))
  iframe HM Hg

/-- **A member's read-only checks give the view's**, after the floor's conversion. -/
theorem txnAuthedV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (γr : ReadNames) (Γ : DistView)
    (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (c : w64) (n : Nat) (L₀ : List EntryModel)
    (tok : Option GoString) (t : TxnModel) :
    memberWV T Γ mid ∗
        □ (∀ m : Nat, authFloorAt (.on (Γ.au mid)) γr c m ={⊤}=∗ authFloorV Γ mid L₀ m) ∗
        txnAuthedL T E γr c n tok t ⊢
      |={⊤}=> txnAuthedV Γ mid L₀ tok t := by
  unfold txnAuthedL txnAuthedV
  rw [hM]
  iintro ⟨#HM, #HF, %info, %m, -, #Hc, #Hb, #Hp, Hf⟩
  ihave #Hb' : infoBindV Γ.kv.rlog tok info $$ [Hb]
  · unfold infoBindV
    iapply (hdrBindV_of_T T (.on (Γ.au mid)) (Γ.au mid) rfl Γ.kv.rlog tok _)
    iframe HM
    rw [← infoBoundT_eq]; iexact Hb
  cases hs : txn.txnSerializable t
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
        txnAuthOnL T E ρ γr c n tok t ⊢
      |={⊤}=> txnAuthVOn Γ mid L₀ tok t := by
  unfold txnAuthOnL txnAuthVOn
  cases hro : txn.txnReadonly t
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨#HM, -, %tw, %htw, #Hg⟩
    imodintro
    iexists tw
    isplitr
    · ipureintro; exact htw
    iapply (writeGrantVOn_M T E ρ Γ mid hM hk tok (irrTxn tw))
    iframe HM Hg
  · simp only [↓reduceIte]
    exact txnAuthedV_M T E γr Γ mid hM c n L₀ tok t

/-- **Server side of `Txn`**: a caller of the entry meets the member's `etcdTxnSpecOnWL` (after an update), its
continuation under `|={⊤}=>`. -/
theorem etcdTxnSpecVOn_M (hrb : receiptBound GF ≤ 2 ^ 62) (HF : authFloorV_M.law (GF := GF))
    (T : IProp GF) [Persistent T] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (cid mid : w64)
    (Γ : DistView) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist)
    (hr : ρ.raft.raft.log = Γ.kv.rlog) (hkr : kvCongr γr.kv Γ.kv) (hhr : γr.kv.hist = Γ.kv.hist)
    (hrr : γr.raft.raft.log = Γ.kv.rlog) :
    ∀ md t Φ Ψe, memberWV T Γ mid ∗ isServerReadM true s E γr ∗ etcdTxnSpecVOn Γ mid md t Φ Ψe ⊢
      |={⊤}=> etcdTxnSpecOnWL T E ρ γr cid mid md t (fun m => iprop(|={⊤}=> Φ m)) Ψe := by
  intro md t Φ Ψe
  unfold etcdTxnSpecVOn etcdTxnSpecOnWL
  iintro ⟨#HM, #Hrd, #HΨe, %Hin, %Q, %L₀, #HL0, Hau, Hk⟩
  imod (HF s E γr Γ mid L₀ hM hkr hhr hrr) $$ [Hrd HL0] with ⟨%c, #Hc, #HFl⟩
  · iframe Hrd HL0
  imod (srvStart_free (GF := GF) E ρ.rd) with ⟨-, #HF0⟩
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hn
  imodintro
  isplitr
  · iexact HΨe
  isplitr
  · ipureintro; exact Hin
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
      · ipureintro; rw [hk.2.2.2.2.2.2.2.2.2.1]; exact H
      unfold kvOpAuOnL
      iexists L₀
      isplitr
      · unfold srvReqLogLb; rw [hr]; iexact HL0
      iapply (kvAu1G_txnGrant_M T E ρ Γ mid hM hk hh _ t L₀ Q)
      iframe HM Ha
  iexists c, [], 0
  iframe Hc HF0 Hn
  iintro %m Hm Ha
  ihave Hs := txnReplied_stOn hrb _ _ _ _ _ _ _ _ _ _ $$ Hm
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
        kvLogOk (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1))⌝ ∗
    (if txn.txnReadonly t then txnReadCheckedD eps Γ γR P L₀ t
    else iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗ writeCheckedD eps Γ γR P (irrTxn tw) L₀)))

/-- **The told grant of a writing transaction, in the client's terms** (`grantD_of_V` per wire transaction). -/
theorem txnGrantD_of_V (Γ : DistView) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om)
    (tok : Option GoString) (t : TxnModel) (L₀ : List EntryModel) (σ : KVState) :
    tokAttV (GF := GF) Γ.kv.rlog P om tok ∗ txnGrantGL Γ.kv (hdrBindV Γ.kv.rlog tok) t L₀ σ ⊢
      opGrantD Γ.kv P (.txn t) L₀ σ ∗ txnGrantGL Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) t L₀ σ := by
  simp only [opGrantD, txnGrantGL]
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
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.kv.rlog P om (auth.mdTokenOf md) ∗ srvReqLogLb γR L₀ ∗
        ((⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗ kvReadAu Γ.kv Q) ∨
          (⌜txn.txnReadonly t = false ∧ (txn.txnPlain t ∨ (Γ.kv.lm = .revocable ∧ txnPlainL t)) ∧
              txnNoZeroEnd t ∧ txnNestOk t⌝ ∗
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
    · iapply (userOk_of_bindV Γ.kv.rlog P om ho _ ⟨W64 0, info.Username', W64 0⟩)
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
    iexists (fun σ => iprop(Q σ ∗ txnGrantGL Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) t L₀ σ)), L₀
    isplitr
    · rw [← hr]; iunfold srvReqLogLb at HL0; iexact HL0
    isplitl [Hau]
    · iright; iright
      isplitr
      · ipureintro; exact ⟨Hw.1, Hw.2.1, Hw.2.2.2⟩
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
    unfold txnGrantGL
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
