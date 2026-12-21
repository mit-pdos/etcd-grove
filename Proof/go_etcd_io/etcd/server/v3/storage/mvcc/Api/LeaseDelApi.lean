/-
**`mvccTxn_leaseDelete.law`** (2026-11-06). Lean-first (no Rocq counterpart). Over the sealed
definitions of `Api.lean` and `EtcdBackend.lean` (imported with `import all`).

The lessor's `Revoke` deletes a lease's record from the `Lease` bucket through the batch transaction
of an open write transaction (`le.b.BatchTx().UnsafeDelete`, under the store's lock). The API's
write transaction (`mvccTxnI`'s write arm) holds the inner store's transaction, whose
`storeTxnWriteIs_leaseDel` gives that delete (the right `storeRb`: the lease bucket's part of the
tracked buckets and `leaseParams`, which the backend share records, `mvccBackend`), leaving a
transaction whose lock token only `Unlock` takes (`ld = true`). Its `End` is `Txn.End.contract`'s
at the transaction's type, at `ld = true` (`txnW_endDue`: `EndApi`'s and `WatchTxnApi`'s write arms
with `ld` general).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.EndDue
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.EndApi
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.WatchTxnApi
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.TrackedLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc
namespace api

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

local notation "pkgInit" => isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc

/-- `isTxnWriteT_endY` at any lock token `ld`. -/
theorem isTxnWriteT_endY_ldDue (D : Option (IProp GF)) (mw s : Loc) (γ : StoreNames) (p p' : PhysNames) (trace : Loc)
    (ilog : Log) (pend : List Change) (puts deletes putSize : w64) (crev : Int) (Z Tr : IProp GF)
    (ld : Bool) (σ : MvccState) (dq : DFrac) (o' : StoreObjs) (hl : σ.log = ilog)
    (hc : σ.crev = crev) :
    isTxnWriteTDue (GF := GF) D mw s (γ.withPhys p) trace ilog pend puts deletes putSize crev Z ld Tr ∗
      curAt (γ.withPhys p') dq o' ⊢
      isTxnEndYDue D mw s (γ.withPhys p) trace (.write ilog pend puts deletes putSize) crev Z
        (Yat (γ.withPhys p) σ) Tr ∗ curAt (γ.withPhys p') dq o' ∗ ⌜p = p'⌝ := by
  subst hl hc
  iintro ⟨H, Hc⟩
  iunfold isTxnWriteTDue at H
  iNamed H
  icases storeTxnWriteIs_splitDue D tw s (γ.withPhys p) σ.log pend σ.crev Z ld $$ Htw
    with ⟨%chs, %ps, Hcore, -, -⟩
  iunfold storeTxnWriteCoreDue at Hcore
  iNamed Hcore
  icases muHeld_cur s (γ.withPhys p) σ.crev ti $$ Hmu with ⟨%o, %Ho, Hpin, Hmub⟩
  ihave %Hv := curAt_agree (γ.withPhys p) (γ.withPhys p') rfl _ _ o o' $$ [Hpin Hc]
  · iframe Hpin Hc
  ihave Hmu := Hmub $$ Hpin
  iunfold slotY at HY
  icases HY with ⟨%cy, HYa, HYp, HYr, HYw⟩
  icases muHeld_wcr s (γ.withPhys p) σ.crev ti _ cy $$ [$Hmu $HYw]
    with ⟨Hmu, HYw, %Hcy⟩
  subst Hcy
  iframe Hc
  isplitl
  · simp only [isTxnEndYDue]
    iexists chs, ps, false, ld
    iunfold isTxnWriteCoreYDue
    iexists tw, ranges
    iframe Hmw Htrc
    iunfold storeTxnWriteCoreYDue
    iexists ti, bt, Locked, ntok, Pw, fw, Dep
    simp only [named]
    iframe Htoks Htok Htw Hcap Hlocked Hw Hclog Hcur Hbv Hwv Htko Hmu HrevMu Hti Hrt Hcres Hlrd
    iframe #
    iunfold Yat
    iframe HYa HYp HYr HYw
    ipureintro; exact ⟨Hbudget, Hps, Hne, Hsh, Htrnn, Hcrev⟩
  ipureintro; exact Hv.2

/-- **The write transaction's `End`, at any lock token `ld`** (`Txn.End.contract`'s write arm, over
the transaction's contents: `mvccTxnI`'s write arm with `ld` in place of `false`). -/
private theorem txnW_endDue (D : Option (IProp GF)) (hEndM : mvcc.metricsTxnWrite.End.specDue (GF := GF) (hG := hG) D)
    (hEndW : mvcc.watchableStoreTxnWrite.End.specDue (GF := GF) (hG := hG) D)
    (ty : go.GoType) (v : val) (γ : StoreNames) (trace : Loc) (σ₀ : MvccState) (pend : List Change)
    (mw s : Loc) (p : PhysNames) (puts deletes putSize : w64) (ld : Bool) :
    ⌜σ₀.pending = none ∧ ChPutsLe etcdKeyMax pend⌝ ∗
      isTxnWriteTDue D mw s (γ.withPhys p) trace σ₀.log pend puts deletes putSize σ₀.crev iprop(True) ld
        iprop(True) ∗
      tokBack s (γ.withPhys p) ∗ certFree (γ.withPhys p) ∗
      wrWrap (interface.mkOk ty v) (γ.withPhys p) s mw σ₀.log ⊢
    ∀ (q : Qp) (B : MvccStorage) (P Q Z : IProp GF) (Φ : val → IProp GF),
      pkgInit ∗ mvccBackend γ q B P ∗ (Q -∗ |={⊤}=> lockPaid D P ∗ Z) ∗
          AU <{ ∃∃ (σ : MvccState), mvccState γ σ }> @ ⊤ \ ↑mvccN, ∅
            <{ ⌜σ = σ₀⌝ ∗ mvccState γ (σ.notify pend) ∗ ⧖ (logCh (σ.log ++ [pend])), COMM
                AU <{ ∃∃ (σ' : MvccState), mvccState γ σ' }> @ ⊤ \ ↑mvccN, ∅
                  <{ ⌜σ' = σ₀.notify pend⌝ ∗ mvccState γ σ'.commitPending, COMM Q }> }> -∗
        ▷ (mvccReaders γ 1 ∗ mvccBackend γ q B P ∗ Z -∗ Φ #()) -∗
        WP (App (Val #(methods ty go!"End" v)) (Val #())) {{ Φ }} := by
  iintro ⟨%Hpp, Htx, Hback, #Hfree, Hwrap⟩ %q %B %P %Q %Z %Φ ⟨#Hpkg, HB, HP, Hau⟩ HΦ
  obtain ⟨Hpn, Hpl⟩ := Hpp
  iapply wp_fupd
  iunfold mvccBackend at HB
  icases HB with ⟨HF, %p', %o', %d, Hcur', %Hd, #Hbk, #Hrg, #Hhp, #Hwts, %Hlp⟩
  iunfold wrWrap at Hwrap
  icases Hwrap with (⟨%Hk, %Hwq⟩ | ⟨%tw, %sw, %γw, ⟨%Hk, %hγw⟩, Hwrap⟩)
  · -- a store without watchers: `*metricsTxnWrite`
    rw [interface_mkOk_inj] at Hk
    obtain ⟨rfl, rfl⟩ := Hk
    icases isTxnWriteT_endY_ldDue D mw s γ p p' trace σ₀.log pend puts deletes putSize σ₀.crev iprop(True)
        iprop(True) ld σ₀ _ o' rfl rfl $$ [$Htx $Hcur'] with ⟨Hte, Hcur', %hpp⟩
    subst hpp
    have hwq' : (γ.withPhys p).watchQ = false := by simpa using Hwq
    iunfold mvccState at Hau
    have hcb := endCb_of_au (GF := GF) (γ.withPhys p) σ₀ σ₀.log pend σ₀.crev Q hwq' rfl Hpn Hpl
    simp only [endAU, StoreNames.withPhys_api] at hcb
    ihave Hcb := hcb $$ Hau
    ihave #Hx : □ (slotF (γ.withPhys p) ∗ api.shareTok γ.api q -∗ False) $$ []
    · iintro !> H
      iapply (slotF_share_excl (γ := γ.withPhys p) (a := γ.api) rfl q) $$ H
    ihave #Hok := certFree_certOkNext (γ.withPhys p) σ₀.log pend $$ Hfree
    iapply (hEndM trace mw s (γ.withPhys p) (.write σ₀.log pend puts deletes putSize) σ₀.crev
        iprop(True) (Yat (γ.withPhys p) σ₀) (api.shareTok γ.api q) Q iprop(True) Z)
        $$ [Hte HP HF Hcb] [HΦ Hback Hcur']
    · iframe Hpkg Hte
      isplitl [HP]
      · simp only [txnEndPreHDue]
        iexists P
        iframe Hhp HP Hok
        rw [logQPre_plain _ _ _ hwq']
        itrivial
      simp only [txnEndX]
      iframe HF Hcb Hx
    inext
    iintro ⟨Hrd, -, -, -, HGR⟩
    simp only [txnEndXPost]
    icases HGR with ⟨HF, HZ⟩
    iunfold tokBack at Hback
    imod Hback $$ Hrd with Hrt
    ihave Hrt : ownToks (GF := GF) γ.api.rdk 1 $$ [Hrt]
    · rw [show γ.api = (γ.withPhys p).api from rfl]; iexact Hrt
    imodintro
    iapply HΦ
    iunfold mvccReaders
    iframe Hrt HZ
    iunfold mvccBackend
    iframe HF
    iexists p, o', d
    iframe Hcur' Hbk Hrg Hhp Hwts
    ipureintro; exact ⟨Hd, Hlp⟩
  · -- a watchable store's: `*watchableStoreTxnWrite`
    rw [interface_mkOk_inj] at Hk
    obtain ⟨rfl, rfl⟩ := Hk
    ihave %hpp : ⌜p = p'⌝ $$ [Htx Hcur']
    · icases isTxnWriteT_endY_ldDue D mw s γ p p' trace σ₀.log pend puts deletes putSize σ₀.crev
          iprop(True) iprop(True) ld σ₀ _ o' rfl rfl $$ [$Htx $Hcur'] with ⟨-, -, %he⟩
      ipureintro; exact he
    subst hpp
    ihave Htx : isTxnWriteTDue D mw s γw.st trace σ₀.log pend puts deletes putSize σ₀.crev iprop(True)
        ld iprop(True) $$ [Htx]
    · rw [hγw]; iexact Htx
    ihave #Hwq : ⌜γw.st.watchQ = true⌝ $$ [Hwrap]
    · iunfold wsWrap at Hwrap
      icases Hwrap with ⟨-, #Hws, -⟩
      iunfold isWatchableStore at Hws
      iNamed Hws
      ipureintro; exact Hwq
    icases Hwq with %Hwq
    ihave Htw : isWatchTxnWriteTDue D tw sw s γw trace σ₀.log pend puts deletes putSize σ₀.crev ld
        iprop(True) $$ [Hwrap Htx]
    · iunfold wsWrap at Hwrap
      icases Hwrap with ⟨#Htw, #Hws, #Hcert⟩
      iunfold isWatchTxnWriteTDue
      iexists mw
      simp only [named]
      iframe Htw Hws Htx Hcert
    iunfold mvccState at Hau
    have hcb := wsEndCbY_of_au (GF := GF) γw σ₀ pend Q Hwq Hpn Hpl
    have ha : γw.st.api = γ.api := by rw [hγw]; rfl
    simp only [endAU, ha] at hcb
    ihave Hcb := hcb $$ Hau
    ihave #Hx : □ (slotF γw.st ∗ api.shareTok γ.api q -∗ False) $$ []
    · iintro !> H
      iapply (slotF_share_excl (γ := γw.st) (a := γ.api) ha q) $$ H
    ihave #Hok : certOkNext γw.st σ₀.log pend $$ []
    · rw [hγw]; iapply certFree_certOkNext; iexact Hfree
    ihave #Hhp' : hookP γw.st P $$ []
    · rw [hγw]; iexact Hhp
    wp_apply (hEndW trace tw sw s γw σ₀.log pend puts deletes putSize P σ₀.crev ld
        (api.shareTok γ.api q) Q iprop(True) Z) $$ [$Htw HP HF Hcb]
      as ⟨Hrd, -, -, HF, HZ⟩
    · iframe HP HF Hcb Hx Hok Hhp'
    iunfold tokBack at Hback
    ihave Hrd : storeReaderC s (γ.withPhys p) $$ [Hrd]
    · rw [← hγw]; iexact Hrd
    imod Hback $$ Hrd with Hrt
    ihave Hrt : ownToks (GF := GF) γ.api.rdk 1 $$ [Hrt]
    · rw [show γ.api = (γ.withPhys p).api from rfl]; iexact Hrt
    imodintro
    iapply HΦ
    iunfold mvccReaders
    iframe Hrt HZ
    iunfold mvccBackend
    iframe HF
    iexists p, o', d
    iframe Hcur' Hbk Hrg Hhp Hwts
    ipureintro; exact ⟨Hd, Hlp⟩

theorem isTxnWriteT_endY_ld (mw s : Loc) (γ : StoreNames) (p p' : PhysNames) (trace : Loc)
    (ilog : Log) (pend : List Change) (puts deletes putSize : w64) (crev : Int) (Z Tr : IProp GF)
    (ld : Bool) (σ : MvccState) (dq : DFrac) (o' : StoreObjs) (hl : σ.log = ilog)
    (hc : σ.crev = crev) :
    isTxnWriteT (GF := GF) mw s (γ.withPhys p) trace ilog pend puts deletes putSize crev Z ld Tr ∗
      curAt (γ.withPhys p') dq o' ⊢
      isTxnEndY mw s (γ.withPhys p) trace (.write ilog pend puts deletes putSize) crev Z
        (Yat (γ.withPhys p) σ) Tr ∗ curAt (γ.withPhys p') dq o' ∗ ⌜p = p'⌝ :=
  isTxnWriteT_endY_ldDue none mw s γ p p' trace ilog pend puts deletes putSize crev Z Tr ld σ dq o' hl hc

/-- `S`'s part of the tracked buckets: the lease bucket's and the rest's. -/
private theorem rbPart_lease_split (γB : backend.BNames) (S : GoString → Prop) (hS : S leaseName)
    (r : GMap GoString backend.BktData) :
    backend.rbPart (GF := GF) γB S r ⊣⊢
      iprop(backend.rbPart γB (· = leaseName) r ∗
        backend.rbPart γB (fun n => S n ∧ n ≠ leaseName) r) := by
  have hset : ∀ n, S n ↔ (n = leaseName ∨ (S n ∧ n ≠ leaseName)) := by
    intro n
    constructor
    · intro h; by_cases hn : n = leaseName
      · exact Or.inl hn
      · exact Or.inr ⟨h, hn⟩
    · rintro (h | ⟨h, -⟩)
      · subst h; exact hS
      · exact h
  refine (backend.rbPart_set γB S _ r hset).trans ?_
  exact backend.rbPart_split γB (· = leaseName) (fun n => S n ∧ n ≠ leaseName) r
    (fun n h1 h2 => h2.2 h1)

theorem mvccTxn_leaseDelete.law_holds (hEndM : mvcc.metricsTxnWrite.End.spec (GF := GF) (hG := hG))
    (hEndW : mvcc.watchableStoreTxnWrite.End.spec (GF := GF) (hG := hG)) :
    mvccTxn_leaseDelete.law (GF := GF) := by
  intro twI (γ : mvcc.StoreNames) trace σ pend q bk Pk t b key k dq S r Φ hS
  iintro ⟨Htx, HB, #Ht, #Hb, Hkey, Hrb, HΦ⟩
  iunfold mvccTxn at Htx
  simp only [mvccTxnI]
  icases Htx with ⟨%mw, %s, %p, %puts, %deletes, %putSize, %Hk0, Htx, Hback, #Hfree, Hwrap⟩
  iunfold mvccBackend at HB
  icases HB with ⟨HF, %p', %o', %d, Hcur', %Hd, #Hbk, #Hrg, #Hhp, #Hwts, %Hlp⟩
  obtain ⟨hpk, hcm, hdB⟩ := Hd
  have hdb : d = bk := hdB
  subst hdb
  icases isTxnWriteT_names mw s γ p p' trace σ.log pend puts deletes putSize σ.crev iprop(True)
      false iprop(True) _ o' $$ [$Htx $Hcur'] with ⟨Htx, Hcur', %hpp⟩
  subst hpp
  -- the delete, through the inner transaction's batch transaction
  iunfold isTxnWriteT at Htx
  iNamed Htx
  icases storeTxnWriteIs_leaseDel tw s (γ.withPhys p) σ.log pend σ.crev iprop(True) $$ Htw
    with ⟨%bt, #HbtB, Hdel⟩
  have ebt : ∀ x, storeBt (GF := GF) (γ.withPhys p) x = bkBt d.be x := by
    intro x; unfold storeBt kbBt; simp only [StoreNames.withPhys_kb, hpk]
  have erb : ∀ x, storeRb (GF := GF) (γ.withPhys p) x =
      iprop(backend.rbPart d.γB (· = leaseName) x ∗ ⌜leaseParams d.P⌝) := by
    intro x; unfold storeRb kbRb; simp only [StoreNames.withPhys_kb, hpk]
  ihave #HbtB' : bkBt (GF := GF) d.be bt $$ []
  · rw [← ebt]; iexact HbtB
  iunfold bkBt at HbtB'
  icases HbtB' with ⟨%t', %hbt, #Ht', -⟩
  icombine Ht Ht' gives %Htt
  subst hbt
  subst Htt
  -- the lease bucket's part, with the backend's parameters (the share's)
  icases (rbPart_lease_split d.γB S hS r).1 $$ Hrb with ⟨HrbL, HrbR⟩
  ihave HrbL : storeRb (GF := GF) (γ.withPhys p) r $$ [HrbL]
  · rw [erb]
    iframe HrbL; ipureintro; exact Hlp
  iapply Hdel $$ %b %key %k %dq %r %Φ Hb Hkey HrbL
  inext
  iintro Htw' Hkey HrbL'
  ihave HrbL' : backend.rbPart (GF := GF) d.γB (· = leaseName) (rbDel r leaseName k) $$ [HrbL']
  · rw [erb]
    icases HrbL' with ⟨H, -⟩; iexact H
  ihave HrbR' : backend.rbPart (GF := GF) d.γB (fun n => S n ∧ n ≠ leaseName) (rbDel r leaseName k)
      $$ [HrbR]
  · iapply (backend.rbPart_congr d.γB _ r (rbDel r leaseName k) ?_).1 $$ HrbR
    intro n hn
    unfold rbDel
    rw [GMap.lookup_insert_ne _ _ (Ne.symm hn.2)]
  iapply HΦ $$ [HF Hcur'] Hkey [HrbL' HrbR']
  · iunfold mvccBackend
    iframe HF
    iexists p, o', d
    iframe Hcur' Hbk Hrg Hhp Hwts
    ipureintro; exact ⟨⟨hpk, hcm, rfl⟩, Hlp⟩
  · iapply (rbPart_lease_split d.γB S hS _).2; iframe HrbL' HrbR'
  -- `End`'s triple: the transaction at `ld = true`
  iintro %Q %Z
  iapply (txnW_endDue none hEndM hEndW twI.ty twI.v γ trace σ pend mw s p puts deletes putSize true) $$
    [Hmw Htw' Htrc Hback Hwrap] %q %(etcdStorage d) %Pk %Q %Z
  iframe Hback Hfree Hwrap
  isplitr
  · ipureintro; exact ⟨Hk0.1, Hk0.2.2⟩
  iunfold isTxnWriteTDue
  iexists tw, ranges
  simp only [named]
  iframe Hmw Htrc
  iunfold storeTxnWriteIs at Htw'
  iexact Htw'


section physical

variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- The physical transaction token to supply once the lease image has been
restored. The same puts are used before deletion and at the final unlock. -/
def leaseUnlock (d : KBReal) (t : Loc) (P : IProp GF) (l : Puts) : IProp GF :=
  iprop(∃ U : IProp GF, U ∗
    unlockAt ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty, #t⟩
      (bkView d.γB) (lateW d.gx) P U l)

/-- An open batch session attached to the write transaction. The transaction
itself is ready to end when the batch token is supplied. -/
@[no_expose] def leaseSession (γ : MvccName) (tw : GoInterfaceOk) (trace : Loc) (σ : MvccState)
    (pend : List Change) (d : KBReal) (t : Loc) (P : IProp GF) (Pr : backend.Data → IProp GF) : IProp GF :=
  iprop(∃ (mw s : Loc) (p : PhysNames) (puts deletes putSize : w64),
    bkLocked d.γB d.P d.be (pendPuts σ.log pend) Pr ∗
    ⌜σ.pending = none ∧ ChPutsLe etcdKeyMax pend⌝ ∗
    isTxnWriteTDue (some (leaseUnlock d t P (pendPuts σ.log pend))) mw s ((γ : StoreNames).withPhys p)
      trace σ.log pend puts deletes putSize σ.crev iprop(True) true iprop(True) ∗
    tokBack s ((γ : StoreNames).withPhys p) ∗ certFree ((γ : StoreNames).withPhys p) ∗
    wrWrap (GoInterface.ok tw) ((γ : StoreNames).withPhys p) s mw σ.log)

private theorem unlockAt_of_hook (bt : GoInterfaceOk) (V : Qp → Bucket → IProp GF)
    (W P Pw U : IProp GF) (l : Puts) :
    unlockAt bt V W P U l ∗ □ (Pw -∗ P) ⊢ unlockAt bt V W Pw U l := by
  unfold unlockAt
  iintro ⟨⟨#H0, #H1⟩, #Hpw⟩
  isplitr
  · iintro !> %Φ !> ⟨HU, %Hl, HW, HPw⟩ HΦ
    iapply H0 $$ [HU HW HPw] HΦ
    ihave HP := Hpw $$ HPw
    iframe HU HW HP
    ipureintro; exact Hl
  iintro !> %q %m %Q %E %Φ !> ⟨HU, Hv, Hback, HPw⟩ HΦ
  iapply H1 $$ %q %m %Q %E [HU Hv Hback HPw] HΦ
  ihave HP := Hpw $$ HPw
  iframe HU Hv Hback HP

/-- Extract the held batch and retain the write transaction with a single
deferred Unlock. One later credit pays for agreement of both registrations. -/
private theorem storeTxnWriteIs_session (tw s : Loc) (γ : StoreNames) (trace : Loc)
    (ilog : Log) (pend : List Change) (crev : Int) (d : KBReal) (t : Loc) (P : IProp GF)
    (Pr : backend.Data → IProp GF) (hk : γ.kb = some d) (hcm : d.cm = true) :
    £ 1 ∗ storeTxnWriteIs tw s γ trace ilog pend crev ∗ hookP γ P ∗ prStamp d.gx Pr ∗
      backend.bF go!"batchTx" d.be ↦□ t ⊢ |={⊤}=>
      bkLocked d.γB d.P d.be (pendPuts ilog pend) Pr ∗
      storeTxnWriteIsDue (some (leaseUnlock d t P (pendPuts ilog pend)))
        tw s γ trace ilog pend crev iprop(True) true := by
  iintro ⟨Hlc, Htx, #Hhp, #Hstamp, #Ht⟩
  iunfold storeTxnWriteIs at Htx
  iNamed Htx
  ihave Hbt' : bkBtWith d.be (lockAt d) bt Locked $$ []
  · rw [← storeBtWith_some hk]; iexact HbtB
  iunfold bkBtWith at Hbt'
  icases Hbt' with ⟨#Hptr, #Hop⟩
  iunfold bkBt at Hptr
  icases Hptr with ⟨%t', %hbt, #Ht', -⟩
  icombine Ht Ht' gives %Htt
  subst hbt
  subst Htt
  iunfold lockAt at Hop
  isimp only [hcm, ↓reduceIte] at Hop
  icases Hop with ⟨%Pr', #Hstamp', %hlock⟩
  subst hlock
  simp only [lockDue, lockedIs] at *
  iunfold bkLocked at Hlocked
  icases Hlocked with ⟨%st, Hheld⟩
  iunfold bkLockedAt at Hheld
  icases Hheld with ⟨Hbatch, Hwb, %Hputs, Hpr⟩
  let v := backend.rbData d.P st.S
  iunfold prStamp at Hstamp Hstamp'
  icases Hstamp with ⟨%Preg, #Hr, #Hrto, -⟩
  icases Hstamp' with ⟨%Preg', #Hr', -, #Hrfrom⟩
  ihave Heq : ▷ ((Pw ≡ P) ∗ (Preg' v ≡ Preg v)) $$ []
  · iunfold hookP at Hhook Hhp
    ihave Hh := saved_prop_agree γ.hook DFrac.discard DFrac.discard Pw P $$ Hhook Hhp
    ihave Hp := saved_pred_agree (prSlot d.gx) DFrac.discard DFrac.discard Preg' Preg v $$ Hr' Hr
    inext; iframe Hh Hp
  imod lc_fupd_elim_later $$ Hlc Heq with ⟨#Heqh, #Heqp⟩
  icases internalEq_iff Pw P $$ Heqh with ⟨#Hpw, -⟩
  icases internalEq_iff (Preg' v) (Preg v) $$ Heqp with ⟨#Hpv, -⟩
  imodintro
  isplitl [Hbatch Hwb Hpr]
  · iunfold bkLocked
    iexists st
    iunfold bkLockedAt
    iframe Hbatch Hwb
    isplitr
    · ipureintro; exact Hputs
    iapply Hrto $$ %v
    iapply Hpv
    iapply Hrfrom $$ %v Hpr
  iunfold storeTxnWriteIsDue
  iexists ti, _, _, chs, ps, ntok, Pw, fw, Dep
  simp only [named]
  iframe
  iframe #
  isplitr
  · ipureintro; exact Hbudget
  isplitr
  · ipureintro; exact Hps
  isplitr
  · iintro Hdue
    iunfold leaseUnlock at Hdue
    icases Hdue with ⟨%U, HU, #Hul⟩
    iexists U
    iframe HU
    have hv : bucketView (GF := GF) γ = bkView d.γB := by
      funext q m; unfold bucketView kbView; rw [hk]
    have hw : storeW (GF := GF) s γ = lateW d.gx := by unfold storeW; rw [hk]
    rw [hv, hw]
    iapply unlockAt_of_hook $$ [$Hul]
    iintro !> HPw
    iapply Hpw $$ HPw
  ipureintro; exact ⟨Hne, Hsh, Htrnn, Hcrev⟩

/-- The ordinary MVCC write transaction becomes a lease session at the
registered predicate. All range deletions precede this transfer. -/
theorem mvccTxn_leaseSession (twI : GoInterfaceOk) (γ : MvccName) (trace : Loc)
    (σ : MvccState) (pend : List Change) (q : Qp) (bk : KBReal) (P : IProp GF)
    (t : Loc) (Pr : backend.Data → IProp GF) :
    £ 1 ∗ mvccTxn (GoInterface.ok twI) γ trace (.write σ pend) ∗
      mvccBackend γ q (etcdStorage bk) P ∗ backend.bF go!"batchTx" bk.be ↦□ t ∗
      prStamp bk.gx Pr ⊢ |={⊤}=>
      leaseSession γ twI trace σ pend bk t P Pr ∗ mvccBackend γ q (etcdStorage bk) P := by
  iintro ⟨Hlc, Htx, HB, #Ht, #Hstamp⟩
  iunfold mvccTxn at Htx
  simp only [mvccTxnI]
  icases Htx with ⟨%mw, %s, %p, %puts, %deletes, %putSize, %Hk0, Htx, Hback, #Hfree, Hwrap⟩
  iunfold mvccBackend at HB
  icases HB with ⟨HF, %p', %o', %d, Hcur', %Hd, #Hbk, #Hrg, #Hhp, #Hwts, %Hlp⟩
  obtain ⟨hpk, hcm, hdB⟩ := Hd
  have hdb : d = bk := hdB
  subst hdb
  icases isTxnWriteT_names mw s γ p p' trace σ.log pend puts deletes putSize σ.crev iprop(True)
      false iprop(True) _ o' $$ [$Htx $Hcur'] with ⟨Htx, Hcur', %hpp⟩
  subst hpp
  iunfold isTxnWriteT at Htx
  iNamed Htx
  imod storeTxnWriteIs_session tw s (γ.withPhys p) trace σ.log pend σ.crev d t P Pr
    hpk hcm $$ [$Hlc $Htw $Hhp $Hstamp $Ht]
      with ⟨Hbatch, Htw⟩
  imodintro
  isplitr [HF Hcur']
  · iunfold leaseSession
    iexists mw, s, p, puts, deletes, putSize
    iframe Hbatch Hback Hfree Hwrap
    isplitr
    · ipureintro; exact ⟨Hk0.1, Hk0.2.2⟩
    iunfold isTxnWriteTDue
    iexists tw, ranges
    simp only [named]
    iframe Hmw Htrc Htw
  iunfold mvccBackend
  iframe HF
  iexists p, o', d
  iframe Hcur' Hbk Hrg Hhp Hwts
  ipureintro; exact ⟨⟨hpk, hcm, rfl⟩, Hlp⟩

private theorem leaseDelete_open (secured : Bool)
    (hDel : backend.batchTxBuffered.UnsafeDelete.specCell (GF := GF) (hG := hG) secured)
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (d : KBReal) (t : Loc) (P : IProp GF) (Pr : backend.Data → IProp GF)
    (hP : bridgeParams d.P) (hlp : leaseParams d.P)
    (l : Puts) (b : GoInterface) (key : GoSlice) (k : GoString) (dq : DFrac)
    (r : backend.Data) (Φ : val → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
    backend.isBackend d.γB d.P (lateW d.gx) P d.be Pr ∗
    backend.bF go!"batchTx" d.be ↦□ t ∗
    bkLocked d.γB d.P d.be l Pr ∗
    globalAddr go_etcd_io.etcd.server.v3.storage.schema.Lease ↦□ b ∗ key ↦*{dq} k ∗
    backend.rbCell secured d.γB leaseName r ∗
    ▷ ((∃ v, Pr v ∗ (Pr (rbDel v leaseName k) -∗ leaseUnlock d t P l)) -∗ key ↦*{dq} k -∗
      backend.rbCell secured d.γB leaseName (rbDel r leaseName k) -∗ Φ #()) ⊢
    WP (App (App (Val #(methods (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"UnsafeDelete" #t))
      (Val #b)) (Val #key)) {{ Φ }} := by
  iintro ⟨#Hpkg, #Hsch, #Hbe, #Ht, Hlocked, #HL, Hkey, Hrb, HΦ⟩
  ihave #Hdel := bt_leaseDelOpenCell secured hDel hUL hID hName hSafe hP d.γB (lateW d.gx) P d.be t Pr
    $$ [$Hpkg $Hsch $Hbe $Ht]
  iapply Hdel $$ %l %b %key %k %dq %r %Φ [$HL $Hlocked $Hkey $Hrb]
  · ipureintro; exact hlp
  inext
  iintro ⟨⟨%v, %U, -, Hpr, Hback, #Hul⟩, Hkey, Hrb, -⟩
  iapply HΦ $$ [Hpr Hback] Hkey Hrb
  iexists v
  iframe Hpr
  iintro Hpr
  iunfold leaseUnlock
  iexists U
  iframe Hul
  iapply Hback
  imodintro; iexact Hpr

/-- The physical lease deletion and its one-shot End. Only the caller's
commit result can spend the old image. The updated image returns to the
batch along with its invariant. No unrestricted lease update is required. -/
abbrev leaseSession_delete.lawAt (secured : Bool) : Prop :=
  ∀ (γ : MvccName) (tw : GoInterfaceOk) (trace : Loc) (σ : MvccState) (pend : List Change)
    (q : Qp) (d : KBReal) (t : Loc) (P : IProp GF) (Pr : backend.Data → IProp GF)
    (b : GoInterface) (key : GoSlice) (k : GoString) (dq : DFrac) (r : backend.Data) (Φ : val → IProp GF)
    (hP : bridgeParams d.P) (hlp : leaseParams d.P),
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
    backend.isBackend d.γB d.P (mvccW d.gx) P d.be Pr ∗ backend.bF go!"batchTx" d.be ↦□ t ∗
    leaseSession γ tw trace σ pend d t P Pr ∗ mvccBackend γ q (etcdStorage d) P ∗
    globalAddr go_etcd_io.etcd.server.v3.storage.schema.Lease ↦□ b ∗ key ↦*{dq} k ∗
    backend.rbCell secured d.γB leaseName r ∗
    ▷ (mvccBackend γ q (etcdStorage d) P -∗ key ↦*{dq} k -∗
      backend.rbCell secured d.γB leaseName (rbDel r leaseName k) -∗
      (∀ (Q Z : IProp GF) (Ψ : val → IProp GF),
        pkgInit ∗ mvccBackend γ q (etcdStorage d) P ∗
          (Q -∗ ∀ v, Pr v ={⊤}=∗ P ∗ Z ∗ Pr (rbDel v leaseName k)) ∗
          AU <{ ∃∃ (σ1 : MvccState), mvccState γ σ1 }> @ ⊤ \ ↑mvccN, ∅
            <{ ⌜σ1 = σ⌝ ∗ mvccState γ (σ1.notify pend) ∗ ⧖ (logCh (σ1.log ++ [pend])), COMM
              AU <{ ∃∃ (σ2 : MvccState), mvccState γ σ2 }> @ ⊤ \ ↑mvccN, ∅
                <{ ⌜σ2 = σ.notify pend⌝ ∗ mvccState γ σ2.commitPending, COMM Q }> }> -∗
        ▷ (mvccReaders γ 1 ∗ mvccBackend γ q (etcdStorage d) P ∗ Z -∗ Ψ #()) -∗
        WP (App (Val #(methods tw.ty go!"End" tw.v)) (Val #())) {{ Ψ }}) -∗ Φ #()) ⊢
    WP (App (App (Val #(methods (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"UnsafeDelete" #t))
      (Val #b)) (Val #key)) {{ Φ }}

theorem leaseSession_delete.lawAt_holds (secured : Bool)
    (hEndM : ∀ D, mvcc.metricsTxnWrite.End.specDue (GF := GF) (hG := hG) D)
    (hEndW : ∀ D, mvcc.watchableStoreTxnWrite.End.specDue (GF := GF) (hG := hG) D)
    (hDel : backend.batchTxBuffered.UnsafeDelete.specCell (GF := GF) (hG := hG) secured)
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    leaseSession_delete.lawAt (GF := GF) secured := by
  intro γ tw trace σ pend q d t P Pr b key k dq r Φ hP hlp
  iintro ⟨#Hpkg, #Hsch, #Hbe, #Ht, Hses, HB, #HL, Hkey, Hrb, HΦ⟩
  iunfold mvccW at Hbe
  iunfold leaseSession at Hses
  icases Hses with ⟨%mw, %s, %p, %puts, %deletes, %putSize, Hlocked, Hrest⟩
  iapply leaseDelete_open secured hDel hUL hID hName hSafe d t P Pr hP hlp (pendPuts σ.log pend)
    b key k dq r Φ $$ [$Hpkg $Hsch $Hbe $Ht $Hlocked $HL $Hkey $Hrb HΦ Hrest HB]
  inext
  iintro ⟨%v, Hpr, Hback⟩ Hkey Hrb
  iapply HΦ $$ HB Hkey Hrb
  iintro %Q %Z %Ψ ⟨#Hmv, HB, Hclose, Hau⟩ HΨ
  let D := some (leaseUnlock (GF := GF) d t P (pendPuts σ.log pend))
  iapply (txnW_endDue D (hEndM D) (hEndW D) tw.ty tw.v γ trace σ pend mw s p puts deletes putSize true)
    $$ Hrest %q %(etcdStorage d) %P %Q %Z %Ψ [$Hmv $HB $Hau Hclose Hpr Hback] HΨ
  iintro HQ
  imod Hclose $$ HQ %v Hpr with ⟨HP, HZ, Hpr⟩
  imodintro
  simp only [D, lockPaid]
  iframe HP HZ
  iapply Hback $$ Hpr

abbrev leaseSession_delete.law : Prop := leaseSession_delete.lawAt (GF := GF) false

theorem leaseSession_delete.law_holds
    (hEndM : ∀ D, mvcc.metricsTxnWrite.End.specDue (GF := GF) (hG := hG) D)
    (hEndW : ∀ D, mvcc.watchableStoreTxnWrite.End.specDue (GF := GF) (hG := hG) D)
    (hDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) :
    leaseSession_delete.law (GF := GF) :=
  leaseSession_delete.lawAt_holds false hEndM hEndW hDel hUL hID hName hSafe

end physical

end proof

end api
end mvcc
end EtcdGrove
end Perennial
