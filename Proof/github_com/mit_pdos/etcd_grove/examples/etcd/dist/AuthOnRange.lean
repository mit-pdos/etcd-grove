/- Lean-first (no Rocq counterpart).

**The auth-on view's `KV/Range` entry** (#84 part 2, AO2 group 3, `notes/p2-AO.md` §1 and "AO2 group 3"): the entry
`etcdSvcOn Γ mid` will hold at `/etcdserverpb.KV/Range` (not yet in `etcdSvc`: AO3), the member's
`client.etcdRangeSpecOnW` text at the view's names. Its reply is the auth-off view's `rangeStOkV` and the read's
check at the member's auth slot `Γ.au mid` (`rangeAuthedV`): the class (`apply.rangeClassFrom`), the info's user
bound by `infoBindV`, the published bound at the check's index, and for a linearizable read the view's floor above
the caller's lower bound `L₀` (`authFloorV`, `Txn`'s) together with the check's permission at a committed requested
prefix `L ⊒ L₀` (`readPermV`: what `KV_GetOn_dist`'s `readCheckedD` asks beyond `txnReadCheckedD`, its
`readAuthedD` and `srvReqLogLb γR L`).

`readPermV` is derived on the server side, where the continuation is under `|={⊤}=>`: the check's verdict names a
state recorded at an index `i ≥ m`, and the floor's `□` conjunct (which opens the member's tie, `authTieReadMask`)
makes it `kvAuth` of a committed `L' ⊒ L₀` (`readPermV_of_floor`). So the client side opens no member invariant.

Both directions, as `Txn`'s (`AuthOnTxn.lean`):

- `etcdRangeSpecVOn_M` (server): a caller of the entry meets the member's `client.etcdRangeSpecOnW`, its continuation
  under `|={⊤}=>`, under `memberWV`, the member's read facts and read names tied to the view, and R3's law
  `authFloorV_M.law` (proved, `AuthOnFloor.lean`; `etcdRangeSpecVOn_M'` has it discharged). No other hypothesis: the
  member's spec is the real one (`client_range_on`).
- `etcdRangeSpecVOn_D` (client): `KV_GetOn_dist`'s premises (a linearizable read) and an attempt's token fact give
  the entry's precondition at any member `mid`; its reply gives the axiom's post there (`rangePostD`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnFloor

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

section range
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## The view's vocabulary -/

/-- **A range's permission at a committed requested prefix above `L₀`** (`readAuthedD`'s, at the check's user and
revision, `authInfoM info`, with the prefix's lower bound at the view's requested log). -/
def readPermV (Γ : DistView) (L₀ : List EntryModel) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (o : OpFull) : IProp GF :=
  iprop(∃ (e : GoString) (L : List EntryModel),
    ⌜L₀ <+: L ∧ apply.authEndOf o.base.rangeEnd e ∧
      auth.permitted (kvAuth Γ.kv L) (auth.authInfoM info) o.key e .read⌝ ∗
    monoListLbOwn Γ.kv.rlog L)

instance readPermV_persistent (Γ : DistView) (L₀ : List EntryModel)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (o : OpFull) :
    Persistent (readPermV (GF := GF) Γ L₀ info o) := by
  unfold readPermV; infer_instance

/-- **A range's check at the view** (`v3rpc.rangeAuthed` at member `mid`'s auth slot, the info's user bound by
`infoBindV`; a linearizable read's floor above `L₀` and its permission at a committed prefix above `L₀`). -/
def rangeAuthedV (Γ : DistView) (mid : w64) (L₀ : List EntryModel) (tok : Option GoString) (o : OpFull) :
    IProp GF :=
  iprop(∃ (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (m : Nat),
    apply.rangeClassFrom (.on (Γ.au mid)) m info o ∗ infoBindV Γ.kv.rlog tok info ∗
    auth.authPubLbM (.on (Γ.au mid)) m ∗
    (if o.base.serializable then iprop(True) else authFloorV Γ mid L₀ m ∗ readPermV Γ L₀ info o))

/-! ## The entry -/

/-- **The auth-on `KV/Range` entry of `Γ` at member `mid`** (`client.etcdRangeSpecOnW` at the view; `L₀` a lower
bound of the requested log for the read's floor). -/
def etcdRangeSpecVOn (Γ : DistView) (mid : w64) :
    GrpcMd → OpFull → (RangeRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : RangeRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ (Q : KVState → IProp GF) (L₀ : List EntryModel), monoListLbOwn Γ.kv.rlog L₀ ∗
      (⌜Q = fun _ => iprop(True)⌝ ∨ (⌜o.base.serializable = false⌝ ∗ kvReadAu Γ.kv Q)) ∗
      ∀ m : RangeRespM, rangeStOkV o Q m -∗ rangeAuthedV Γ mid L₀ (auth.mdTokenOf md) o -∗ Φ m)

/-! ## Server side -/

/-- `rangeReplyOk` gives `rangeStOkV` (`rangeAns_st`'s argument, at one member's reply). -/
theorem rangeReplyOk_stV (hrb : receiptBound GF ≤ 2 ^ 62) (E : apply.AEnv GF) (γr : ReadNames) (c : w64)
    (F : mvcc.Log) (o : OpFull) (cid mid : w64) (Q : KVState → IProp GF) (m : RangeRespM) :
    rangeReplyOk E γr c F o cid mid Q m ⊢ rangeStOkV o Q m := by
  unfold rangeStOkV
  iintro H
  iunfold rangeReplyOk at H
  icases H with ⟨%l, #Hc, %Hk, %Hl, -, HQ⟩
  ihave ⟨%lt, HQ⟩ : iprop(∃ lt : LeaseTable,
      if o.base.serializable then iprop(True) else □ Q (kvStateOf l lt)) $$ [HQ]
  · cases hser : o.base.serializable
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases HQ with ⟨%lt, -, #HQ⟩; iexists lt; iexact HQ
    · iexists []; simp only [↓reduceIte]; itrivial
  ihave %Hlk := srvLogCert_logOk _ _ hrb $$ Hc
  obtain ⟨hlen, hlen', hrev, -, -, hle, hcount, hsel, -⟩ := Hl
  have h2 : sint.Z (W64 ((l.length : Int) - 1)) = (l.length : Int) - 1 := by word
  have hle' : sint.Z o.base.rev ≤ (l.length : Int) - 1 := by rw [hrev, h2] at hle; exact hle
  have hn : sint.nat (W64 ((l.length : Int) - 1)) = l.length - 1 := by unfold sint.nat; word
  have hRR : (kvStateOf l lt).readRev o.base.rev =
      sint.nat (mvcc.rangeRev m.hdr.revision o.base.rev) := by
    unfold KVState.readRev mvcc.rangeRev
    rw [kvStateOf_rev, hrev]
    by_cases h0 : sint.Z o.base.rev ≤ 0
    · simp only [h0, ↓reduceIte]; rw [hn]
    · simp only [h0, ↓reduceIte]
  have hRle : sint.nat (mvcc.rangeRev m.hdr.revision o.base.rev) ≤ l.length - 1 := by
    unfold mvcc.rangeRev; rw [hrev]
    by_cases h0 : sint.Z o.base.rev ≤ 0
    · simp only [h0, ↓reduceIte]; exact hn ▸ Nat.le_refl _
    · simp only [h0, ↓reduceIte]
      show (sint.Z o.base.rev).toNat ≤ l.length - 1
      omega
  iexists kvStateOf l lt
  iframe HQ
  ipureintro
  rw [hRR, kvStateOf_at_kvs l _ hRle]
  refine ⟨?_, hsel, hcount, ?_, ?_, kvLogOk_of l Hlk.1 Hlk.2.2 Hlk.2.1
    (by intro he; rw [he] at hlen; simp at hlen) Hk⟩
  · rw [kvStateOf_rev]; omega
  · rw [hrev, kvStateOf_rev]
    congr 1
    omega
  · unfold kvRevFits; rw [kvStateOf_rev]; omega

/-- **The check's permission at a committed prefix**: the verdict's recorded state is at or after the floor's
index, so the floor's `□` conjunct makes it `kvAuth` of a committed `L' ⊒ L₀`. -/
theorem readPermV_of_floor (Γ : DistView) (mid : w64) (L₀ : List EntryModel) (m : Nat)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (o : OpFull) :
    authFloorV Γ mid L₀ m ∗ apply.rangeClassFrom (.on (Γ.au mid)) m info o ⊢
      |={⊤}=> readPermV (GF := GF) Γ L₀ info o := by
  unfold authFloorV apply.rangeClassFrom readPermV
  simp only [auth.permVerdictFrom]
  iintro ⟨⟨%L, %i0, %Hi0, -, -, #Hw⟩, %e, %He, ⟨%i, %st, #Hst, %Hp⟩, -, -⟩
  have hE : authTieReadMask ⊆ (⊤ : CoPset) ∧ i0 ≤ i := ⟨fun _ _ => CoPset.mem_full, by omega⟩
  ihave Hw' := Hw $$ %⊤ %i %st %hE Hst
  imod Hw' with ⟨%L', %HL', #HL'⟩
  imodintro
  iexists e, L'
  iframe HL'
  ipureintro
  refine ⟨HL'.1, He, ?_⟩
  rw [← HL'.2]
  exact Hp.2 trivial

/-- **A member's range check gives the view's**, after the floor's conversion. -/
theorem rangeAuthedV_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (γr : ReadNames) (Γ : DistView)
    (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (c : w64) (n : Nat) (L₀ : List EntryModel)
    (tok : Option GoString) (o : OpFull) :
    memberWV T Γ mid ∗
        □ (∀ m : Nat, authFloorAt (.on (Γ.au mid)) γr c m ={⊤}=∗ authFloorV Γ mid L₀ m) ∗
        v3rpc.rangeAuthed T E γr c n tok o ⊢
      |={⊤}=> rangeAuthedV Γ mid L₀ tok o := by
  unfold v3rpc.rangeAuthed rangeAuthedV
  rw [hM]
  iintro ⟨#HM, #HF, %info, %m, -, #Hc, #Hb, #Hp, Hf⟩
  ihave #Hb' : infoBindV Γ.kv.rlog tok info $$ [Hb]
  · unfold infoBindV
    iapply (hdrBindV_of_T T (.on (Γ.au mid)) (Γ.au mid) rfl Γ.kv.rlog tok _)
    iframe HM
    rw [← infoBoundT_eq]; iexact Hb
  cases hs : o.base.serializable
  · simp only [Bool.false_eq_true, ↓reduceIte]
    imod HF $$ Hf with #Hf'
    imod (readPermV_of_floor Γ mid L₀ m info o) $$ [Hf' Hc] with #Hr
    · iframe Hf' Hc
    imodintro
    iexists info, m
    iframe Hc Hb' Hp Hf' Hr
  · simp only [↓reduceIte]
    imodintro
    iexists info, m
    iframe Hc Hb' Hp

/-- **Server side of `Range`**: a caller of the entry meets the member's `client.etcdRangeSpecOnW` (after an
update), its continuation under `|={⊤}=>`. -/
theorem etcdRangeSpecVOn_M (hrb : receiptBound GF ≤ 2 ^ 62) (HF : authFloorV_M.law (GF := GF))
    (T : IProp GF) [Persistent T] (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64)
    (Γ : DistView) (hM : E.authMode = .on (Γ.au mid)) (hkr : kvCongr γr.kv Γ.kv) (hhr : γr.kv.hist = Γ.kv.hist)
    (hrr : γr.raft.raft.log = Γ.kv.rlog) :
    ∀ md o Φ Ψe, memberWV T Γ mid ∗ isServerReadM true s E γr ∗ etcdRangeSpecVOn Γ mid md o Φ Ψe ⊢
      |={⊤}=> client.etcdRangeSpecOnW T E γr cid mid md o (fun m => iprop(|={⊤}=> Φ m)) Ψe := by
  intro md o Φ Ψe
  unfold etcdRangeSpecVOn client.etcdRangeSpecOnW
  iintro ⟨#HM, #Hrd, #HΨe, %Q, %L₀, #HL0, Hau, Hk⟩
  imod (HF s E γr Γ mid L₀ hM hkr hhr hrr) $$ [Hrd HL0] with ⟨%c, #Hc, #HFl⟩
  · iframe Hrd HL0
  imod (srvStart_free (GF := GF) E γr) with ⟨-, #HF0⟩
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hn
  imodintro
  isplitr
  · iexact HΨe
  iexists c, [], Q, 0
  iframe Hc HF0 Hn
  isplitl [Hau]
  · icases Hau with (%H | ⟨%H, #Ha⟩)
    · ileft; ipureintro; exact H
    · iright
      isplitr
      · ipureintro; exact H
      rw [kvReadAu_names γr.kv Γ.kv hkr.1]; iexact Ha
  iintro %m Hm Ha
  ihave Hs := rangeReplyOk_stV hrb _ _ _ _ _ _ _ _ _ $$ Hm
  imod (rangeAuthedV_M T E γr Γ mid hM c 0 L₀ _ o) $$ [HM HFl Ha] with Ha'
  · iframe HM HFl Ha
  imodintro
  iapply Hk $$ Hs Ha'

/-- `etcdRangeSpecVOn_M` with R3 discharged (`authFloorV_M_law_holds`). -/
theorem etcdRangeSpecVOn_M' (hrb : receiptBound GF ≤ 2 ^ 62)
    (T : IProp GF) [Persistent T] (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (cid mid : w64)
    (Γ : DistView) (hM : E.authMode = .on (Γ.au mid)) (hkr : kvCongr γr.kv Γ.kv) (hhr : γr.kv.hist = Γ.kv.hist)
    (hrr : γr.raft.raft.log = Γ.kv.rlog) :
    ∀ md o Φ Ψe, memberWV T Γ mid ∗ isServerReadM true s E γr ∗ etcdRangeSpecVOn Γ mid md o Φ Ψe ⊢
      |={⊤}=> client.etcdRangeSpecOnW T E γr cid mid md o (fun m => iprop(|={⊤}=> Φ m)) Ψe :=
  etcdRangeSpecVOn_M hrb authFloorV_M_law_holds T s E γr cid mid Γ hM hkr hhr hrr

/-! ## Client side -/

/-- **The `authd` range post at member `mid`**, for `KV_GetOn_dist`'s caller update `Q`. -/
def rangePostD [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames) (P : Option GoString)
    (L₀ : List EntryModel) (o : OpFull) (Q : KVState → IProp GF) (mid : w64) (m : RangeRespM) : IProp GF :=
  iprop(servedBy eps Γ mid -∗ ∃ σ : KVState, □ Q σ ∗
    ⌜sint.Z o.base.rev ≤ (σ.rev : Int) ∧
      txn.srvRangeOk o (σ.at (σ.readRev o.base.rev)).kvs m.kvs m.more ∧
      m.hdr.revision = W64 (σ.rev : Int) ∧ kvRevFits σ.rev ∧ kvLogOk σ⌝ ∗
    readCheckedD eps Γ γR P L₀ o)

/-- `KV_GetOn_dist`'s update premise, as stated, is `etcdRangeSpecVOn_D`'s (`kvReadAu` at the identity). -/
theorem getOnAu_readAu (γk : KVNames) (Q : KVState → IProp GF) :
    (□ (⌜Q = fun _ => iprop(True)⌝ ∨
        AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) : IProp GF) ⊢
      ⌜Q = fun _ => iprop(True)⌝ ∨ kvReadAu γk Q := by
  unfold kvReadAu kvAu
  iintro #H
  icases H with (%h | #H)
  · ileft; ipureintro; exact h
  · iright; iexact H

/-- **Client side of `Range`**: `KV_GetOn_dist`'s premises (a linearizable read of `o`, its wire model) and an
attempt's token fact give the entry's precondition at any member `mid`; its reply gives the axiom's post there. -/
theorem etcdRangeSpecVOn_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (mid : w64)
    (md : GrpcMd) (o : OpFull) (hser : o.base.serializable = false) (L₀ : List EntryModel)
    (Q : KVState → IProp GF) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.kv.rlog P om (auth.mdTokenOf md) ∗ srvReqLogLb γR L₀ ∗
        (⌜Q = fun _ => iprop(True)⌝ ∨ kvReadAu Γ.kv Q) ⊢
      etcdRangeSpecVOn Γ mid md o (rangePostD eps Γ γR P L₀ o Q mid) Ψe := by
  unfold etcdRangeSpecVOn
  iintro ⟨#HΨe, #Ha, #HL0, Hu⟩
  isplitr
  · iexact HΨe
  iexists Q, L₀
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL0; iexact HL0
  isplitl [Hu]
  · icases Hu with (%H | #Hau)
    · ileft; ipureintro; exact H
    · iright
      isplitr
      · ipureintro; exact hser
      iexact Hau
  iintro %m Hm Hc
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
  · iapply (userOk_of_bindV Γ.kv.rlog P om ho _ ⟨W64 0, info.Username', W64 0⟩)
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

end range

end authon
end etcd_dist
end EtcdGrove
end Perennial
