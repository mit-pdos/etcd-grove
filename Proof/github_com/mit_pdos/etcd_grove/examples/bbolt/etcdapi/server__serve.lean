/-
Lean-first (no Rocq counterpart).

The proof of `server.serve` (W3d): the first frame read whole (`recv`) is, by `reqP`, the conversation's
first request (`frames_parse` at no request read); its slot is claimed (`depSlot_claim`: the deposit,
both events' tokens, the call, the answers' and the base's authorities). A `reqDefrag` goes to
`server.defrag` (its spec, proved in W5) and is answered with its code. Any other request is served with
`s.mu` read-held, its reader token borrowed from `srvMu`'s pool with the thread's level 0 (`borrowL`):
`oneShot`, `view` or `shared` and `answer` (`ansFor`'s `txn` rows from their `knownEv`; the answer's
protocol fact under its bound, `ans_snoc_if`); or a session's `Begin(w)` (`DB.Begin`, the read LP and the
raise or the writer's reset, as in `oneShot`), answered, then `serveSession`. The deferred `RUnlock`, the
pool's level 0 back (`giveBackL`), and `c.Close()` end it.
-/
module

public import Proof.AbstractBullets
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__serve
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__serveSession
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__oneShot
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__view
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__shared
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__defrag
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.answer
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.recv
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.send
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.rollback
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__byte1
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__bool1
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__u64
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__ops
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__byte1
public import Spec.go_etcd_io.bbolt.DB__Begin
public import Net.Spec.net.Conn__Close
public import Perennial.Proof.sync.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvTxLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ServeLemmas

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -12% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

set_option maxHeartbeats 4000000 in
theorem server.serve.wp_proof
    (wp_recv : recv.spec (GF := GF) (hG := hG))
    (wp_send : send.spec (GF := GF) (hG := hG))
    (wp_answer : answer.spec (GF := GF) (hG := hG))
    (wp_rollback : rollback.spec (GF := GF) (hG := hG))
    (wp_dbyte1 : dec.byte1.spec (GF := GF) (hG := hG))
    (wp_dbool1 : dec.bool1.spec (GF := GF) (hG := hG))
    (wp_du64 : dec.u64.spec (GF := GF) (hG := hG))
    (wp_dops : dec.ops.spec (GF := GF) (hG := hG))
    (wp_ebyte1 : enc.byte1.spec (GF := GF) (hG := hG))
    (wp_defrag : server.defrag.spec (GF := GF) (hG := hG))
    (wp_oneShot : server.oneShot.spec (GF := GF) (hG := hG))
    (wp_view : server.view.spec (GF := GF) (hG := hG))
    (wp_shared : server.shared.spec (GF := GF) (hG := hG))
    (wp_serveSession : server.serveSession.spec (GF := GF) (hG := hG))
    (hBegin : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.DB.Begin.spec (GF := GF) (hG := hG))
    (hRead : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvRead.law (GF := GF) (hG := hG))
    (hRaise : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvRaise.law (GF := GF) (hG := hG))
    (hVals : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvVals.law (GF := GF) (hG := hG))
    (hReset : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt], srvReset.law (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG)) :
    server.serve.spec (GF := GF) (hG := hG) := by
  intro _ _ _ _ _ s g sn c a h3 hfs
  wp_start as ⟨#Hmu, #Hsnap, #Haddr, Hacc, Htt⟩
  ihave #Hslots : depSlotsCtx (Gg := hG.goose_globalGS) $$ []
  · ihave #Ha2 := Haddr
    unfold etcdapiAddr
    icases Ha2 with ⟨-, #H⟩
    iexact H
  unfold acceptedS
  icases Hacc with ⟨%cn, #Hconn, Hend, Hfresh, Hrdl⟩
  unfold connEnd
  icases Hend with ⟨Hsend, Hrecv⟩
  icases sendTok_connIs_keep cn true ansP [] $$ Hsend with ⟨Hsend, #Hci⟩
  ihave #Hc0 : (∃ t la ra, ⌜c = interface.mkOk (go.PointerType net.TCPConn.ty) #t⌝ ∗
      net.connAt (GF := GF) t cn true a la ra) $$ []
  · unfold net.isConn
    icases Hconn with ⟨%t, %la, %ra, %Hct, #Hc⟩
    iexists t, la, ra
    iframe Hc
    ipureintro; exact Hct
  icases Hc0 with ⟨%tc, %la, %rra, %Hct, #Hca⟩
  subst Hct
  try wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  ihave HrL := recvTok_L (Gg := hG.goose_globalGS) cn true _ _ $$ Hrecv
  wp_apply wp_recv _ cn true a reqP [] false $$ [HrL Hrdl] as %dv %okR ⟨%got, %rb', HrL, Hrdl, %Hdv, Hres⟩
  · iframe Hconn HrL Hrdl
  rcases dv with ⟨dsl, dok⟩
  icases Hres with (⟨%Hf, Hnil⟩ | ⟨%bd, ⟨%Hokt, %Hgot, %Hbd⟩, Hbd⟩)
  · subst Hf
    try wp_auto
    wp_apply wp_Close tc cn true a la rra (fun _ => iprop(True)) $$ [] as %cerr -
    · iframe Hca
      imod close_au (Gg := hG.goose_globalGS) cn true $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
      imodintro
      iexists st, dd
      iframe Hst Hd
      iintro %res %st' %d' %Hco Hst' Hd'
      imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
      imodintro
      itrivial
    try wp_auto
    iapply HΦ
    iexact Htt
  subst Hokt Hgot
  wp_auto_lc 2
  simp only at Hdv
  subst Hdv
  rw [List.nil_append] at *
  icases recvTokL_sentLb (Gg := hG.goose_globalGS) cn true _ _ $$ HrL with ⟨HrL, #HsW⟩
  ihave HrT := recvTokL_later (Gg := hG.goose_globalGS) cn true _ _ $$ HrL
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HrT with HrT
  icases recvTok_proto (Gg := hG.goose_globalGS) cn true _ _ $$ HrT with ⟨HrT, #Hpp⟩
  unfold protoPrefix
  icases Hpp with (%Hnil | ⟨%ext, %Hext, #HP⟩)
  · exfalso
    have := congrArg List.length Hnil
    simp [frame_length'] at this
  have hbd63 : bd.length < 2 ^ 63 := by have h26 : bd.length ≤ 2 ^ 26 := Hbd; omega
  ihave #HPc := HP
  unfold reqP
  icases HPc with ⟨%γs, %k, %rs', #Hslot, #Hlb', ⟨%Hw', %Hok'⟩, #Hask', -, %Hb'⟩
  unfold convSlot
  icases Hslot with ⟨#Hof, #Hsinv⟩
  isimp only [Bool.not_true] at HsW
  ihave Hcl := depSlot_claim (Gg := hG.goose_globalGS) (O := Unit) ⊤ (fun _ _ => CoPset.mem_full) cn γs
    convReady_slotReady (frame bd) ⟨bd, List.prefix_refl _⟩ (convDeposit k) (fun (_ : Unit) => iprop(True))
    $$ Hslots Hsinv Hfresh HsW Hlc2
  iapply fupd_wp
  imod Hcl with ⟨Hdep, -⟩
  imodintro
  subst Hw'
  obtain ⟨y, -, hbdy, more, hmore⟩ := frames_parse encReq (A := []) (Or.inl (List.nil_prefix))
    hbd63 Hb' (by rw [show frames (([] : List Req).map encReq) = [] from rfl, List.nil_append]; exact Hext)
  subst hbdy hmore
  simp only [List.nil_append, List.singleton_append] at Hok' Hb'
  unfold convDeposit
  icases Hdep with ⟨HlpR, HlpC, Hanss, Hbase, %τc, #Hcall⟩
  ihave Hdec : decOwn d_ptr (DFrac.own 1) (encReq y) true $$ [d Hbd]
  · unfold decOwn; iexists dsl; iframe
  wp_apply wp_dbyte1 $$ [$Hdec] as %x0 ⟨%rest1, %ok1, Hdec, %Hx0⟩
  icases threadTok_level0.1 $$ Htt with ⟨H0, Ht1⟩
  ihave #Hn0 : ([∗list] i ↦ x ∈ ([] : List Ans), ansOk (GF := GF) k i x) $$ []
  · iapply BigSepL.bigSepL_nil.2
    iempintro
  rcases y with ⟨w, cm, ops⟩ | ops | ops | w | o | cf | l
  · -- reqTxn
    obtain ⟨rfl, hok⟩ : more = [] ∧ ∀ o ∈ ops, opOk w o := by
      cases more with
      | nil => exact ⟨rfl, Hok'⟩
      | cons m ms => simp [reqsOk] at Hok'
    simp only [encReq, encByte, encBool, List.singleton_append, List.cons_append, List.append_assoc] at Hx0
    obtain ⟨rfl, rfl, rfl⟩ := Hx0
    wp_auto_lc 2
    ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
    · iPkgInit
    ihave #Hmu' := Hmu
    unfold srvMu
    icases Hmu' with ⟨%R, %dir, %jd, %γsd, #Hdir, #Hshr, #Hguard, ⟨%γp, #Hpool⟩, #Hsa⟩
    iapply fupd_wp
    imod threadPool.borrowL srvMuN 0 γp _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool H0] with ⟨HR, Hloan⟩
    · iframe Hpool H0
    imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HR with HR
    imodintro
    wp_apply sync.RWMutex.wp_RLock (sMu s) (srvMuR (GF := GF) s g sn R dir) $$ [$Hsync $HR] as ⟨Hrl, HM⟩
    iapply fupd_wp
    imod lc_fupd_elim_later (E := ⊤) $$ Hlc2 HM with HM
    imodintro
    unfold srvMuR
    icases HM with ⟨%cfg, Hsh, Hpath⟩
    try wp_auto
    wp_apply wp_dbool1 $$ [$Hdec] as %w1 ⟨%r1, %o1, Hdec, %Hx1⟩
    obtain ⟨hw1, rfl, rfl⟩ := Hx1
    have hw1' : w = w1 := by rw [hw1]; cases w <;> decide
    subst hw1'
    try wp_auto
    wp_apply wp_dbool1 $$ [$Hdec] as %c1 ⟨%r2, %o2, Hdec, %Hx2⟩
    try simp only [List.singleton_append] at Hx2
    obtain ⟨hc1, rfl, rfl⟩ := Hx2
    have hc1' : cm = c1 := by rw [hc1]; cases cm <;> decide
    subst hc1'
    try wp_auto
    wp_apply wp_dops $$ [$Hdec] as %sl ⟨%r3, %o3, %ops3, Hdec, Hsl, %Hx3⟩
    obtain ⟨rfl, rfl, rfl⟩ := Hx3.2.2 ops [] rfl (List.append_nil _).symm
    unfold decOwn
    icases Hdec with ⟨%dsl3, Hd, Hdsl3⟩
    try wp_auto
    wp_apply wp_oneShot s g sn cfg _ k.tok w cm sl ops3 (DFrac.own 1) h3 hfs
      (fun o ho => ⟨hok o ho, (hok o ho).2.2.2.2.2⟩)
      $$ [$Hsh $Hsnap $HlpR $HlpC $Hsl $Ht1] as %code %rsl ⟨Hsh, Ht1, Hsl, %res, Hres, Hkn⟩
    · isplitr
      · iexists τc; iexact Hcall
      iintro ⟨%hw, %hc⟩
      subst hw hc
      unfold commitAsked
      iapply Hask'
      ipureintro; rfl
    ihave #Hfor : (□ ansFor (GF := GF) k ([] ++ [Req.txn w cm ops3] ++ []) ([] : List Ans).length
        (Req.txn w cm ops3) (Ans.txn code res)) $$ [Hkn]
    · by_cases hg : txnGood code ops3 res
      · ispecialize Hkn $$ %hg
        icases Hkn with #Hkn
        imodintro
        simp only [ansFor]
        iintro %_
        iexact Hkn
      · imodintro
        simp only [ansFor]
        iintro %h
        exact absurd h hg
    imod ans_snoc_if cn γs k [] (Ans.txn code res) _ (Req.txn w cm ops3) (by simp) (by simp)
      $$ Hof Hanss Hn0 Hlb' Hfor with ⟨-, -, HPa⟩
    try wp_auto
    wp_apply wp_answer _ cn true a ansP [] code rsl res (DFrac.own 1) $$ [$Hconn $Hres $Hsend HPa]
      as ⟨%wr, -, -, -⟩
    · iintro %hb
      ispecialize HPa $$ %hb
      rw [show ([] : List w8) ++ frame (encAns (Ans.txn code res)) =
        frames (([] : List Ans).map encAns) ++ frame (encAns (Ans.txn code res)) from rfl]
      iexact HPa
    try wp_auto
    wp_apply sync.RWMutex.wp_RUnlock (sMu s) _ $$ [$Hsync $Hrl Hsh Hpath]
      as HR
    · iexists cfg
      iframe Hsh Hpath
    iapply fupd_wp
    imod threadPool.giveBackL srvMuN 0 γp _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool Hloan HR] with H0
    · iframe Hpool Hloan HR
    imodintro
    try wp_auto
    wp_apply wp_Close tc cn true a la rra (fun _ => iprop(True)) $$ [] as %cerr -
    · iframe Hca
      imod close_au (Gg := hG.goose_globalGS) cn true $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
      imodintro
      iexists st, dd
      iframe Hst Hd
      iintro %res %st' %d' %Hco Hst' Hd'
      imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
      imodintro
      itrivial
    try wp_auto
    iapply HΦ
    iapply threadTok_level0.2
    iframe H0 Ht1

  · -- reqView
    obtain ⟨rfl, hok⟩ : more = [] ∧ ∀ o ∈ ops, opOk false o := by
      cases more with
      | nil => exact ⟨rfl, Hok'⟩
      | cons m ms => simp [reqsOk] at Hok'
    simp only [encReq, encByte, encBool, List.singleton_append, List.cons_append, List.append_assoc] at Hx0
    obtain ⟨rfl, rfl, rfl⟩ := Hx0
    wp_auto_lc 2
    ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
    · iPkgInit
    ihave #Hmu' := Hmu
    unfold srvMu
    icases Hmu' with ⟨%R, %dir, %jd, %γsd, #Hdir, #Hshr, #Hguard, ⟨%γp, #Hpool⟩, #Hsa⟩
    iapply fupd_wp
    imod threadPool.borrowL srvMuN 0 γp _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool H0] with ⟨HR, Hloan⟩
    · iframe Hpool H0
    imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HR with HR
    imodintro
    wp_apply sync.RWMutex.wp_RLock (sMu s) (srvMuR (GF := GF) s g sn R dir) $$ [$Hsync $HR] as ⟨Hrl, HM⟩
    iapply fupd_wp
    imod lc_fupd_elim_later (E := ⊤) $$ Hlc2 HM with HM
    imodintro
    unfold srvMuR
    icases HM with ⟨%cfg, Hsh, Hpath⟩
    try wp_auto
    wp_apply wp_dops $$ [$Hdec] as %sl ⟨%r3, %o3, %ops3, Hdec, Hsl, %Hx3⟩
    obtain ⟨rfl, rfl, rfl⟩ := Hx3.2.2 ops [] rfl (List.append_nil _).symm
    unfold decOwn
    icases Hdec with ⟨%dsl3, Hd, Hdsl3⟩
    try wp_auto
    wp_apply wp_view s g sn cfg _ k.tok sl ops3 (DFrac.own 1) h3 hok
      $$ [$Hsh $Hsnap $HlpR $Hsl $Ht1] as %code %rsl ⟨Hsh, Ht1, Hsl, %res, Hres, Hkn⟩
    · iexists τc; iexact Hcall
    ihave #Hfor : (□ ansFor (GF := GF) k ([] ++ [Req.view ops3] ++ []) ([] : List Ans).length
        (Req.view ops3) (Ans.txn code res)) $$ [Hkn]
    · by_cases hg : txnGood code ops3 res
      · ispecialize Hkn $$ %hg
        icases Hkn with #Hkn
        imodintro
        simp only [ansFor]
        iintro %_
        iexact Hkn
      · imodintro
        simp only [ansFor]
        iintro %h
        exact absurd h hg
    imod ans_snoc_if cn γs k [] (Ans.txn code res) _ (Req.view ops3) (by simp) (by simp)
      $$ Hof Hanss Hn0 Hlb' Hfor with ⟨-, -, HPa⟩
    try wp_auto
    wp_apply wp_answer _ cn true a ansP [] code rsl res (DFrac.own 1) $$ [$Hconn $Hres $Hsend HPa]
      as ⟨%wr, -, -, -⟩
    · iintro %hb
      ispecialize HPa $$ %hb
      rw [show ([] : List w8) ++ frame (encAns (Ans.txn code res)) =
        frames (([] : List Ans).map encAns) ++ frame (encAns (Ans.txn code res)) from rfl]
      iexact HPa
    try wp_auto
    wp_apply sync.RWMutex.wp_RUnlock (sMu s) _ $$ [$Hsync $Hrl Hsh Hpath]
      as HR
    · iexists cfg
      iframe Hsh Hpath
    iapply fupd_wp
    imod threadPool.giveBackL srvMuN 0 γp _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool Hloan HR] with H0
    · iframe Hpool Hloan HR
    imodintro
    try wp_auto
    wp_apply wp_Close tc cn true a la rra (fun _ => iprop(True)) $$ [] as %cerr -
    · iframe Hca
      imod close_au (Gg := hG.goose_globalGS) cn true $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
      imodintro
      iexists st, dd
      iframe Hst Hd
      iintro %res %st' %d' %Hco Hst' Hd'
      imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
      imodintro
      itrivial
    try wp_auto
    iapply HΦ
    iapply threadTok_level0.2
    iframe H0 Ht1

  · -- reqShared
    obtain ⟨rfl, hok⟩ : more = [] ∧ ∀ o ∈ ops, opOk false o := by
      cases more with
      | nil => exact ⟨rfl, Hok'⟩
      | cons m ms => simp [reqsOk] at Hok'
    simp only [encReq, encByte, encBool, List.singleton_append, List.cons_append, List.append_assoc] at Hx0
    obtain ⟨rfl, rfl, rfl⟩ := Hx0
    wp_auto_lc 2
    ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
    · iPkgInit
    ihave #Hmu' := Hmu
    unfold srvMu
    icases Hmu' with ⟨%R, %dir, %jd, %γsd, #Hdir, #Hshr, #Hguard, ⟨%γp, #Hpool⟩, #Hsa⟩
    iapply fupd_wp
    imod threadPool.borrowL srvMuN 0 γp _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool H0] with ⟨HR, Hloan⟩
    · iframe Hpool H0
    imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HR with HR
    imodintro
    wp_apply sync.RWMutex.wp_RLock (sMu s) (srvMuR (GF := GF) s g sn R dir) $$ [$Hsync $HR] as ⟨Hrl, HM⟩
    iapply fupd_wp
    imod lc_fupd_elim_later (E := ⊤) $$ Hlc2 HM with HM
    imodintro
    unfold srvMuR
    icases HM with ⟨%cfg, Hsh, Hpath⟩
    try wp_auto
    wp_apply wp_dops $$ [$Hdec] as %sl ⟨%r3, %o3, %ops3, Hdec, Hsl, %Hx3⟩
    obtain ⟨rfl, rfl, rfl⟩ := Hx3.2.2 ops [] rfl (List.append_nil _).symm
    unfold decOwn
    icases Hdec with ⟨%dsl3, Hd, Hdsl3⟩
    try wp_auto
    wp_apply wp_shared s g sn cfg _ k.tok sl ops3 (DFrac.own 1) h3 hok
      $$ [$Hsh $Hsnap $HlpR $Hsl $Ht1] as %code %rsl ⟨Hsh, Ht1, Hsl, %res, Hres, Hkn⟩
    · iexists τc; iexact Hcall
    ihave #Hfor : (□ ansFor (GF := GF) k ([] ++ [Req.shared ops3] ++ []) ([] : List Ans).length
        (Req.shared ops3) (Ans.txn code res)) $$ [Hkn]
    · by_cases hg : txnGood code ops3 res
      · ispecialize Hkn $$ %hg
        icases Hkn with #Hkn
        imodintro
        simp only [ansFor]
        iintro %_
        iexact Hkn
      · imodintro
        simp only [ansFor]
        iintro %h
        exact absurd h hg
    imod ans_snoc_if cn γs k [] (Ans.txn code res) _ (Req.shared ops3) (by simp) (by simp)
      $$ Hof Hanss Hn0 Hlb' Hfor with ⟨-, -, HPa⟩
    try wp_auto
    wp_apply wp_answer _ cn true a ansP [] code rsl res (DFrac.own 1) $$ [$Hconn $Hres $Hsend HPa]
      as ⟨%wr, -, -, -⟩
    · iintro %hb
      ispecialize HPa $$ %hb
      rw [show ([] : List w8) ++ frame (encAns (Ans.txn code res)) =
        frames (([] : List Ans).map encAns) ++ frame (encAns (Ans.txn code res)) from rfl]
      iexact HPa
    try wp_auto
    wp_apply sync.RWMutex.wp_RUnlock (sMu s) _ $$ [$Hsync $Hrl Hsh Hpath]
      as HR
    · iexists cfg
      iframe Hsh Hpath
    iapply fupd_wp
    imod threadPool.giveBackL srvMuN 0 γp _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool Hloan HR] with H0
    · iframe Hpool Hloan HR
    imodintro
    try wp_auto
    wp_apply wp_Close tc cn true a la rra (fun _ => iprop(True)) $$ [] as %cerr -
    · iframe Hca
      imod close_au (Gg := hG.goose_globalGS) cn true $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
      imodintro
      iexists st, dd
      iframe Hst Hd
      iintro %res %st' %d' %Hco Hst' Hd'
      imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
      imodintro
      itrivial
    try wp_auto
    iapply HΦ
    iapply threadTok_level0.2
    iframe H0 Ht1

  · -- reqBegin
    simp only [encReq, encByte, encBool, List.singleton_append, List.cons_append] at Hx0
    obtain ⟨rfl, rfl, rfl⟩ := Hx0
    wp_auto_lc 2
    ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
    · iPkgInit
    ihave #Hmu' := Hmu
    unfold srvMu
    icases Hmu' with ⟨%R, %dir, %jd, %γsd, #Hdir, #Hshr, #Hguard, ⟨%γp, #Hpool⟩, #Hsa⟩
    iapply fupd_wp
    imod threadPool.borrowL srvMuN 0 γp _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool H0] with ⟨HR, Hloan⟩
    · iframe Hpool H0
    imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HR with HR
    imodintro
    wp_apply sync.RWMutex.wp_RLock (sMu s) (srvMuR (GF := GF) s g sn R dir) $$ [$Hsync $HR] as ⟨Hrl, HM⟩
    iapply fupd_wp
    imod lc_fupd_elim_later (E := ⊤) $$ Hlc2 HM with HM
    imodintro
    unfold srvMuR
    icases HM with ⟨%cfg, Hsh, Hpath⟩
    try wp_auto
    wp_apply wp_dbool1 $$ [$Hdec] as %w1 ⟨%r1, %o1, Hdec, %Hx1⟩
    obtain ⟨hw1, rfl, rfl⟩ := Hx1
    have hw1' : w = w1 := by rw [hw1]; cases w <;> decide
    subst hw1'
    unfold decOwn
    icases Hdec with ⟨%dsl3, Hd, Hdsl3⟩
    try wp_auto
    unfold srvShare
    icases Hsh with ⟨%db, Hdb, #Hbolt, #Hgen, Hcell, Hkey, %Rk, %dirk, %jk, %γsk, #Hsak⟩
    ihave #Hgen' := Hgen
    unfold srvGenCtx
    icases Hgen' with ⟨#Hsrv, #Hlog, #Hclk, %hγ, -, -⟩
    icases (threadTokFrom_succ 1 (by omega)).1 $$ Ht1 with ⟨H1, Ht2⟩
    icases (threadTokFrom_succ 2 (by omega)).1 $$ Ht2 with ⟨H2, H3⟩
    ihave H1 : levelTok cfg.γ.lvl $$ [H1]
    · rw [hγ.2]; iexact H1
    -- a share of the writer right, for a writable transaction (R4-A: `srvWrShare`)
    iapply (wp_ncfupd _ _ (by rfl))
    unfold ncfupd
    iintro Hnc
    ihave Hsh := srvWrShare g sn cfg (sync.rfrac).half $$ [$Hsrv $Hcell]
    imod Hsh $$ Hnc with ⟨Hnc, Hcell, %qw, Hwr⟩
    imodintro
    iframe Hnc
    ihave Hpk : (if w then iprop(bbolt.boltWrM cfg.γ qw false false ∗ (if false then bbolt.boltCloser cfg.γ else emp))
          else iprop(levelTok cfg.γ.lvl ∗
          readAUOf cfg.γ (readPost sn g cfg (sync.rfrac).half k.tok))) ∗
        (if w then iprop(srvCell sn (sync.rfrac).half (.live cfg) ∗ lpR k.tok ∗ levelTok cfg.γ.lvl) else emp)
        $$ [Hcell HlpR H1 Hwr]
    · cases w
      · isimp only [Bool.false_eq_true, ↓reduceIte]
        iframe H1
        iapply hRead g sn cfg (sync.rfrac).half k.tok τc hγ.1
        iframe Hsrv Hlog Hclk Hcell HlpR Hcall
      · isimp only [↓reduceIte, Bool.false_eq_true]
        rw [← bbolt.boltWr_eq_M]
        iframe
    icases Hpk with ⟨Hpre, Hkeep⟩
    try wp_auto
    wp_apply (hBegin true db cfg.γ w (readPost sn g cfg (sync.rfrac).half k.tok) qw false false false) $$ [Hbolt Hpre]
      as %tx %err Hpost
    · iframe Hbolt Hpre
    icases Hpost with (⟨%Herr, #Htxdb, %D, Htx⟩ | ⟨⟨%Herr, %Htx0⟩, -, Hback⟩)
    · -- `Begin` succeeded
      subst Herr
      ihave Hst : |NC={⊤}=> (srvCell sn (sync.rfrac).half (.live cfg) ∗
          (if w then levelTok cfg.γ.lvl else emp) ∗
          bbolt.boltTx tx cfg.γ 1 (if w then bbolt.TxView.wr D else bbolt.TxView.ro D) ∗
          ∃ (es0 : List Ev) (τ : Clk), evDur (es0 ++ [Ev.read k.tok τ]) ∗ clkLb τ ∗
            ⌜D = stEnd es0 ∧ valsNE D⌝) $$ [Htx Hkeep]
      · unfold ncfupd
        iintro Hnc
        cases w
        · isimp only [Bool.false_eq_true, ↓reduceIte] at Htx
          isimp only [Bool.false_eq_true, ↓reduceIte]
          icases Htx with ⟨Htx, %ν, HP, #Hsyn⟩
          iunfold readPost at HP
          icases HP with ⟨Hcell, %es0, %τ, #Hlb, #Hτ, %hD⟩
          ihave Hraise := hRaise g sn cfg (sync.rfrac).half (es0 ++ [Ev.read k.tok τ]) ν
            (by rw [nCommits_snoc_read]; exact hD.2) $$ [$Hsrv $Hlog $Hcell $Hlb $Hsyn]
          imod Hraise $$ Hnc with ⟨Hnc, Hcell, #Hdur⟩
          ihave Hv := hVals g sn cfg (sync.rfrac).half (es0 ++ [Ev.read k.tok τ]) $$ [$Hsrv $Hlog $Hcell $Hlb]
          imod Hv $$ Hnc with ⟨Hnc, Hcell, %hv⟩
          rw [stEnd_snoc_read, ← hD.1] at hv
          imodintro
          iframe Hnc Hcell Htx
          iexists es0, τ
          iframe Hdur Hτ
          ipureintro; exact ⟨hD.1, hv⟩
        · isimp only [↓reduceIte] at Htx
          icases Htx with ⟨Htx, -⟩
          isimp only [↓reduceIte] at Hkeep
          isimp only [↓reduceIte]
          icases Hkeep with ⟨Hcell, Hlp, H1⟩
          ihave Hr := hReset g sn cfg (sync.rfrac).half k.tok τc tx D hfs $$ [$Hsrv $Hlog $Hclk $Hcell $Htx $Hlp $Hcall]
          imod Hr $$ Hnc with ⟨Hnc, Hcell, Htx, %es0, %τ, #Hdur, #Hτ, %hD⟩
          ihave Hv := srvValsDur g sn (es0 ++ [Ev.read k.tok τ]) $$ [$Hsrv $Hlog $Hdur]
          imod Hv $$ Hnc with ⟨Hnc, %hv⟩
          rw [stEnd_snoc_read, ← hD] at hv
          imodintro
          iframe Hnc Hcell Htx H1
          iexists es0, τ
          iframe Hdur Hτ
          ipureintro; exact ⟨hD, hv⟩
      try wp_auto
      iapply (wp_ncfupd _ _ (by rfl))
      unfold ncfupd
      iintro Hnc
      imod Hst $$ Hnc with ⟨Hnc, Hcell, H1, Htx, %es0, %τ, #Hdur, #Hτ, %hD⟩
      imodintro
      iframe Hnc
      try wp_auto
      iapply fupd_wp
      imod monoListAuthOwn_update_app [D] $$ Hbase with ⟨-, #Hblb⟩
      imodintro
      ihave #HbIs : baseIs (GF := GF) k D $$ []
      · unfold baseIs
        iapply monoListIdxOwn_get 0 D rfl $$ Hblb
      ihave He : encOwn e_ptr [] $$ [e]
      · unfold encOwn
        iexists _
        iframe
        isplitl
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      try simp only [codeOK, codeErr]
      wp_apply wp_ebyte1 $$ [$He] as He
      unfold encOwn
      icases He with ⟨%esl, He, Hesl, Hcap⟩
      ihave Hesl : esl ↦* encAns (Ans.code cOK) $$ [Hesl]
      · rw [show encAns (Ans.code cOK) = [] ++ encByte (W8 0) from rfl]
        iexact Hesl
      ihave #Hfor : (□ ansFor (GF := GF) k ([] ++ [Req.begin w] ++ more) ([] : List Ans).length
          (Req.begin w) (Ans.code cOK)) $$ []
      · imodintro
        simp only [ansFor]
        iintro %_
        iexists D, es0, τ
        iframe HbIs Hdur Hτ
        ipureintro; exact hD.1
      imod ans_snoc cn γs k [] (Ans.code cOK) _ (Req.begin w) (by simp) (by simp [encAns, encByte])
        (by simp) $$ Hof Hanss Hn0 Hlb' Hfor with ⟨Hanss, Hoks, #HPa⟩
      ihave #HPa' : (□ ansP (GF := GF) cn ([] ++ frame (encAns (Ans.code cOK)))) $$ []
      · imodintro
        rw [show ([] : List w8) ++ frame (encAns (Ans.code cOK)) =
          frames (([] : List Ans).map encAns) ++ frame (encAns (Ans.code cOK)) from rfl]
        iexact HPa
      try wp_auto
      wp_apply wp_send _ cn true a ansP [] esl (encAns (Ans.code cOK)) (DFrac.own 1)
        $$ [$Hconn $Hesl $Hsend $HPa'] as %okS ⟨%wsent, -, Hsend, %Hws⟩
      cases okS
      · -- the answer not sent: roll back
        ihave Hlvw : (if w then iprop(lpC (GF := GF) k.tok ∗ levelTok 1) else emp) $$ [HlpC H1]
        · cases w
          · isimp only [Bool.false_eq_true, ↓reduceIte]
            iempintro
          · isimp only [↓reduceIte] at H1
            isimp only [↓reduceIte]
            iframe HlpC
            rw [← hγ.2]
            iexact H1
        try wp_auto
        wp_apply wp_rollback tx cfg.γ (if w then bbolt.TxView.wr D else bbolt.TxView.ro D) $$ [$Htx]
          as ⟨Hdone, Hrb⟩
        have hrw : (if w then bbolt.TxView.wr D else bbolt.TxView.ro D).rw = w := by cases w <;> rfl
        try wp_auto
        wp_apply sync.RWMutex.wp_RUnlock (sMu s) _ $$ [$Hsync $Hrl Hdb Hcell Hkey Hpath]
          as HR
        · iexists cfg
          iframe Hpath
          iexists db
          iframe Hdb Hbolt Hgen Hcell Hkey
          iexists Rk, dirk, jk, γsk; iexact Hsak
        iapply fupd_wp
        imod threadPool.giveBackL srvMuN 0 γp _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool Hloan HR] with H0
        · iframe Hpool Hloan HR
        imodintro
        try wp_auto
        wp_apply wp_Close tc cn true a la rra (fun _ => iprop(True)) $$ [] as %cerr -
        · iframe Hca
          imod close_au (Gg := hG.goose_globalGS) cn true $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
          imodintro
          iexists st, dd
          iframe Hst Hd
          iintro %res %st' %d' %Hco Hst' Hd'
          imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
          imodintro
          itrivial
        try wp_auto
        iapply HΦ
        iapply threadTok_level0.2
        iframe H0
        iapply serve_levels k.tok w _ cfg.γ.lvl hrw hγ.2 h3
        iframe Hlvw Hrb H2 H3
      · -- the session
        obtain rfl := Hws.2 rfl
        try wp_auto
        ihave Hlvw : (if w then iprop(lpC (GF := GF) k.tok ∗ levelTok 1) else emp) $$ [HlpC H1]
        · cases w
          · isimp only [Bool.false_eq_true, ↓reduceIte]
            iempintro
          · isimp only [↓reduceIte] at H1
            isimp only [↓reduceIte]
            iframe HlpC
            rw [← hγ.2]
            iexact H1
        ihave Ht2 : threadTokFrom (GF := GF) 2 $$ [H2 H3]
        · iapply (threadTokFrom_succ 2 (by omega)).2
          iframe H2 H3
        ihave Hcs : convS (GF := GF) (interface.mkOk (go.PointerType net.TCPConn.ty) #tc) k [Req.begin w]
            [Ans.code cOK] $$ [Hanss Hoks Hsend HrT Hrdl]
        · isimp only [List.nil_append] at Hanss Hoks
          unfold convS
          iexists cn, a, γs, rb'
          iframe Hconn Haddr Hof Hanss Hoks Hrdl
          isplitr
          · iapply monoListLbOwn_le [Req.begin w] (by simp) $$ Hlb'
          unfold connEnd
          rw [show frames ([Ans.code cOK].map encAns) = [] ++ frame (encAns (Ans.code cOK)) by simp [frames],
            show frames ([Req.begin w].map encReq) = frame (encReq (Req.begin w)) by simp [frames]]
          try unfold reqP
          try unfold convSlot
          try unfold convDeposit
          iframe Hsend HrT
        ihave Hsh : srvShare s g sn cfg sync.rfrac $$ [Hdb Hcell Hkey]
        · unfold srvShare srvGenCtx
          iexists db
          iframe Hdb Hbolt Hgen Hcell Hkey
          iexists Rk, dirk, jk, γsk; iexact Hsak
        wp_apply wp_serveSession s tx w _ g sn cfg sync.rfrac k D h3 hfs hD.2
          $$ [$Hsh $Hsnap $Htx $HbIs $Hcs $Hlvw $Ht2] as ⟨Hsh, Ht1, -⟩
        try wp_auto
        wp_apply sync.RWMutex.wp_RUnlock (sMu s) _ $$ [$Hsync $Hrl Hsh Hpath]
          as HR
        · iexists cfg
          try unfold srvShare srvGenCtx
          iframe Hsh Hpath
        iapply fupd_wp
        imod threadPool.giveBackL srvMuN 0 γp _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool Hloan HR] with H0
        · iframe Hpool Hloan HR
        imodintro
        try wp_auto
        wp_apply wp_Close tc cn true a la rra (fun _ => iprop(True)) $$ [] as %cerr -
        · iframe Hca
          imod close_au (Gg := hG.goose_globalGS) cn true $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
          imodintro
          iexists st, dd
          iframe Hst Hd
          iintro %res %st' %d' %Hco Hst' Hd'
          imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
          imodintro
          itrivial
        try wp_auto
        iapply HΦ
        iapply threadTok_level0.2
        iframe H0 Ht1
    · -- `Begin` failed
      obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
        cases err with
        | nil => exact absurd rfl Herr
        | ok ei => exact ⟨ei, rfl⟩
      ihave Hcl : |NC={⊤}=> (srvCell sn (sync.rfrac).half (.live cfg) ∗ levelTok cfg.γ.lvl) $$ [Hback Hkeep]
      · unfold ncfupd
        iintro Hnc
        cases w
        · isimp only [Bool.false_eq_true, ↓reduceIte] at Hback
          icases Hback with ⟨H1, Hau⟩
          ihave Hself := readAUOf_self cfg.γ _ $$ Hau
          imod Hself $$ Hnc with ⟨Hnc, %Dν, HP⟩
          iunfold readPost at HP
          icases HP with ⟨Hcell, -⟩
          imodintro
          iframe
        · isimp only [↓reduceIte] at Hkeep
          icases Hkeep with ⟨Hcell, -, H1⟩
          imodintro
          iframe
      iapply (wp_ncfupd _ _ (by rfl))
      unfold ncfupd
      iintro Hnc
      imod Hcl $$ Hnc with ⟨Hnc, Hcell, H1⟩
      imodintro
      iframe Hnc
      try wp_auto
      ihave He : encOwn e_ptr [] $$ [e]
      · unfold encOwn
        iexists _
        iframe
        isplitl
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      try simp only [codeOK, codeErr]
      wp_apply wp_ebyte1 $$ [$He] as He
      unfold encOwn
      icases He with ⟨%esl, He, Hesl, Hcap⟩
      ihave Hesl : esl ↦* encAns (Ans.code cErr) $$ [Hesl]
      · rw [show encAns (Ans.code cErr) = [] ++ encByte (W8 2) from rfl]
        iexact Hesl
      ihave #Hfor : (□ ansFor (GF := GF) k ([] ++ [Req.begin w] ++ more) ([] : List Ans).length
          (Req.begin w) (Ans.code cErr)) $$ []
      · imodintro
        simp only [ansFor]
        iintro %h
        exact absurd h (by decide)
      imod ans_snoc cn γs k [] (Ans.code cErr) _ (Req.begin w) (by simp) (by simp [encAns, encByte])
        (by simp) $$ Hof Hanss Hn0 Hlb' Hfor with ⟨-, -, #HPa⟩
      ihave #HPa' : (□ ansP (GF := GF) cn ([] ++ frame (encAns (Ans.code cErr)))) $$ []
      · imodintro
        rw [show ([] : List w8) ++ frame (encAns (Ans.code cErr)) =
          frames (([] : List Ans).map encAns) ++ frame (encAns (Ans.code cErr)) from rfl]
        iexact HPa
      try wp_auto
      wp_apply wp_send _ cn true a ansP [] esl (encAns (Ans.code cErr)) (DFrac.own 1)
        $$ [$Hconn $Hesl $Hsend $HPa'] as %okS -
      ihave Ht1 : threadTokFrom (GF := GF) 1 $$ [H1 H2 H3]
      · iapply (threadTokFrom_succ 1 (by omega)).2
        isplitl [H1]
        · rw [← hγ.2]; iexact H1
        iapply (threadTokFrom_succ 2 (by omega)).2
        iframe H2 H3
      try wp_auto
      wp_apply sync.RWMutex.wp_RUnlock (sMu s) _ $$ [$Hsync $Hrl Hdb Hcell Hkey Hpath]
        as HR
      · iexists cfg
        iframe Hpath
        iexists db
        iframe Hdb Hbolt Hgen Hcell Hkey
        iexists Rk, dirk, jk, γsk; iexact Hsak
      iapply fupd_wp
      imod threadPool.giveBackL srvMuN 0 γp _ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hpool Hloan HR] with H0
      · iframe Hpool Hloan HR
      imodintro
      try wp_auto
      wp_apply wp_Close tc cn true a la rra (fun _ => iprop(True)) $$ [] as %cerr -
      · iframe Hca
        imod close_au (Gg := hG.goose_globalGS) cn true $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
        imodintro
        iexists st, dd
        iframe Hst Hd
        iintro %res %st' %d' %Hco Hst' Hd'
        imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
        imodintro
        itrivial
      try wp_auto
      iapply HΦ
      iapply threadTok_level0.2
      iframe H0 Ht1
  · exfalso; simp [reqsOk] at Hok'
  · exfalso; simp [reqsOk] at Hok'
  · -- reqDefrag
    simp only [encReq, encByte, List.singleton_append] at Hx0
    obtain ⟨rfl, rfl, rfl⟩ := Hx0
    try wp_auto
    wp_apply wp_du64 $$ [$Hdec] as %lim ⟨%rest2, %ok2, Hdec, %Hx2⟩
    rw [if_pos (by rw [encU64, u64Le_length]; decide)] at Hx2
    obtain ⟨hl, hr2, hok2⟩ := Hx2
    have hl' : lim = l := by
      rw [hl, encU64, List.take_of_length_le (by rw [u64Le_length]; decide), u64Le_to_word]
    subst hl' hok2
    unfold decOwn
    icases Hdec with ⟨%dsl2, Hd, Hdsl2⟩
    try wp_auto
    icases (threadTokFrom_succ 1 (by omega)).1 $$ Ht1 with ⟨H1, Ht2⟩
    wp_apply wp_defrag s g sn lim hfs $$ [$Hmu $Hsnap $H1] as %code ⟨H1, %hcode⟩
    ihave He : encOwn e_ptr [] $$ [e]
    · unfold encOwn
      iexists _
      iframe
      isplitl
      · iapply ownSlice_nil
      · iapply ownSliceCap_nil
    wp_apply wp_ebyte1 $$ [$He] as He
    unfold encOwn
    icases He with ⟨%esl, He, Hesl, Hcap⟩
    ihave Hesl : esl ↦* encAns (Ans.code code) $$ [Hesl]
    · rw [show encAns (Ans.code code) = [] ++ encByte code from rfl]
      iexact Hesl
    have hx63 : (encAns (Ans.code code)).length < 2 ^ 63 := by simp [encAns, encByte]
    ihave #Hfor : (□ ansFor (GF := GF) k ([] ++ [Req.defrag lim] ++ more) ([] : List Ans).length
        (Req.defrag lim) (Ans.code code)) $$ []
    · imodintro
      simp only [ansFor]
      ipureintro; trivial
    imod ans_snoc cn γs k [] (Ans.code code) _ (Req.defrag lim) (by simp) hx63 (by simp)
      $$ Hof Hanss Hn0 Hlb' Hfor with ⟨-, -, #HPa⟩
    ihave #HPa' : (□ ansP (GF := GF) cn ([] ++ frame (encAns (Ans.code code)))) $$ []
    · imodintro
      rw [show ([] : List w8) ++ frame (encAns (Ans.code code)) =
        frames (([] : List Ans).map encAns) ++ frame (encAns (Ans.code code)) from rfl]
      iexact HPa
    try wp_auto
    wp_apply wp_send _ cn true a ansP [] esl (encAns (Ans.code code)) (DFrac.own 1)
      $$ [$Hconn $Hesl $Hsend $HPa'] as %okS -
    try wp_auto
    wp_apply wp_Close tc cn true a la rra (fun _ => iprop(True)) $$ [] as %cerr -
    · iframe Hca
      imod close_au (Gg := hG.goose_globalGS) cn true $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
      imodintro
      iexists st, dd
      iframe Hst Hd
      iintro %res %st' %d' %Hco Hst' Hd'
      imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
      imodintro
      itrivial
    try wp_auto
    iapply HΦ
    iapply threadTok_level0.2
    iframe H0
    iapply (threadTokFrom_succ 1 (by omega)).2
    iframe H1 Ht2

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
