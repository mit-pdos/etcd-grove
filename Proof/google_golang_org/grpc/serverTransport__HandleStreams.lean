/-
The proof of `grpc.serverTransport.HandleStreams`
(`Spec/google_golang_org/grpc/serverTransport__HandleStreams.lean`). The head through `cli_read_rawHead`,
the ticket claimed (`callHead_claim`) and given to `operateHeaders` as a choice (`Qd ∧` the refusal's
update: `att_refuse` there, `att_claim` from `Qd` once dispatched), the call dispatched (`srv_dispatch`).
The loop keeps the bytes read (the head, data frames `A`, a close `c`, a cancel `x`), the reader's put
count (`γq.c`: the number of data frames, or `streamDone` reached, after which nothing is put) and its
half of `γq.rd` (the client's close queued). The `streamReadDone` branch of a data frame (a
`STREAM_CLOSED` reset) is unreachable: a data frame after the client's close is no client's
(`cli_read_next`), and `streamReadDone` holds only after it (`srvStE_readDone`).
-/
module

public import Spec.google_golang_org.grpc.serverTransport__HandleStreams
public import Spec.google_golang_org.grpc.serverTransport__operateHeaders
public import Spec.google_golang_org.grpc.serverTransport__drainReads
public import Spec.google_golang_org.grpc.serverTransportStream__closeStream
public import Spec.google_golang_org.grpc.readFrameKind
public import Spec.google_golang_org.grpc.readHeaderBlock
public import Spec.google_golang_org.grpc.readData
public import Spec.google_golang_org.grpc.recvQueue__put
public import Spec.google_golang_org.grpc.contextErr
public import Proof.google_golang_org.grpc.InvGrpcDialAddr
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
import all Proof.google_golang_org.grpc.InvGrpcCallLib

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]
variable [package_sem : google_golang_org.grpc.Assumptions] [net_sem : net.Assumptions]
variable [io_sem : _root_.Perennial.io.Assumptions]

theorem grpc.serverTransport.HandleStreams.wp_proof
    (wp_readFrameKind : grpc.readFrameKind.spec (GF := GF) (hG := hG))
    (wp_readHeaderBlock : grpc.readHeaderBlock.spec (GF := GF) (hG := hG))
    (wp_readData : grpc.readData.spec (GF := GF) (hG := hG))
    (wp_operateHeaders : grpc.serverTransport.operateHeaders.spec (GF := GF) (hG := hG))
    (wp_drainReads : grpc.serverTransport.drainReads.spec (GF := GF) (hG := hG))
    (wp_closeStream : grpc.serverTransportStream.closeStream.spec (GF := GF) (hG := hG))
    (wp_put : grpc.recvQueue.put.spec_q (GF := GF) (hG := hG))
    (wp_contextErr : grpc.contextErr.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    grpc.serverTransport.HandleStreams.spec (GF := GF) (hG := hG) := by
  intro t Svc Ps sc γ ctx cd hf
  wp_start as ⟨#Ht, Hsp, Hrt, Hfresh, #Hslots, #Hctx, Hh⟩
  ihave #HtS : srvTransIs t Svc Ps sc γ $$ []
  · iexact Ht
  iunfold srvTransIs at Ht
  icases Ht with ⟨%dch, %γd, #Hconn, #Hca, #Hcis, #Hpeer, #Hmx, -⟩
  ihave #Hpoll := _root_.Perennial.net.connAt_poll _ _ _ _ _ _ $$ Hca
  ihave #Hio := _root_.Perennial.net.connAt_io _ _ _ _ _ _ $$ Hca
  ihave ⟨%edl, #Hed⟩ := internal.poll.errDeadlineExceeded_of_pkgInit $$ Hpoll
  ihave #Hioi := io.isInit_access $$ Hio
  icases Hioi with ⟨-, -, -, -, HEOF, HUEOF, -⟩
  unfold errors.newVar
  icases HEOF with ⟨%x1, #Heof, -, -⟩
  icases HUEOF with ⟨%x2, #Hueof, -, -⟩
  ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Hgi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hgi with ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨%xh, #Hhl, -⟩, ⟨%xm, #Hmf, #Hmfe⟩, -⟩
  ihave #Hracc := wireReadAcc_recvTokL (GF := GF) sc.cn true (grpcCliP Svc) clientPrefaceBytes
  wp_auto
  wp_apply wp_readFrameKind sc.c sc.cn true sc.a sc.la sc.ra
      (fun got => recvTokL (Gg := hG.goose_globalGS) sc.cn true (grpcCliP Svc) (clientPrefaceBytes ++ got))
      iprop(True) _ _ _ $$ [Hrt] as %k %rerr (⟨%hre, Hrt⟩ | ⟨%hre, Hrt, -, -⟩)
  · iframe Hca Hio Heof Hueof Hed Hracc
    rw [List.append_nil]
    iexact Hrt
  rotate_left
  · -- the read failed
    (try wp_auto)
    cases rerr with
    | nil => exact absurd rfl hre
    | ok ii =>
      (try wp_auto)
      iapply HΦ; itrivial
  subst hre
  (try wp_auto)
  by_cases hk : k = W8 1
  rotate_left
  · rw [decide_eq_false hk]
    (try wp_auto)
    iapply HΦ; itrivial
  subst hk
  rw [decide_eq_true rfl]
  have hfh : (W8 1 : w8) = frameHead := rfl
  rw [hfh]
  (try wp_auto)
  ihave #Hracc2 := wireReadAcc_recvTokL (GF := GF) sc.cn true (grpcCliP Svc)
    (clientPrefaceBytes ++ [frameHead])
  wp_apply wp_readHeaderBlock sc.c sc.cn true sc.a sc.la sc.ra
      (fun got => recvTokL (Gg := hG.goose_globalGS) sc.cn true (grpcCliP Svc)
        ((clientPrefaceBytes ++ [frameHead]) ++ got)) iprop(True) _ _ _ _ _ $$ [Hrt]
      as %fsl %herr (⟨%q, %hs, %hq, Hrt, Hfs⟩ | ⟨%lb, %hl, Hrt⟩ | ⟨%got, %hm, Hrt⟩ | ⟨%got, %hne, Hrt, -, -⟩)
  · iframe Hca Hio Heof Hueof Hed Hmf Hhl Hracc2 Hbin
    rw [List.append_nil]
    iexact Hrt
  rotate_left
  · obtain ⟨rfl, -⟩ := hl
    (try wp_auto)
    iapply HΦ; itrivial
  · obtain ⟨rfl, -⟩ := hm
    (try wp_auto)
    iapply HΦ; itrivial
  · cases herr with
    | nil => exact absurd rfl hne
    | ok ii =>
      (try wp_auto)
      iapply HΦ; itrivial
  obtain ⟨rfl, hq4, hqm, hparse⟩ := hq
  wp_auto_lc 4
  -- the head: the client's, which opens a call
  have hql : q.length < 2 ^ 32 := by unfold maxHeaderBlock at hqm; omega
  have hbytes : (clientPrefaceBytes ++ [frameHead]) ++ (be32 q.length ++ q) =
      clientPrefaceBytes ++ frameHead :: (be32 q.length ++ q) := by simp
  rw [hbytes]
  icases recvTokL_proto (Gg := hG.goose_globalGS) sc.cn true (grpcCliP Svc) _ $$ Hrt with ⟨Hrt, Hpp⟩
  imod (lc_fupd_elim_later (PROP := IProp GF) (E := ⊤)) $$ Hlc1 Hpp with #Hpp
  icases cli_read_rawHead Svc sc.cn frameHead q (hfPairs hs) hql hparse $$ Hpp
    with ⟨%hhd, %κ, %ent, #Hhead⟩
  obtain ⟨hhf, hok, hlow⟩ := hhd
  rw [hhf]
  icases recvTokL_sentLb (Gg := hG.goose_globalGS) sc.cn true (grpcCliP Svc) _ $$ Hrt with ⟨Hrt, #Hlb⟩
  rw [show (!true) = false from rfl]
  imod callHead_claim ⊤ (by simp) Svc sc.cn (hfPairs hs) κ ent _ (List.prefix_refl _)
    $$ Hslots Hhead Hfresh Hlb Hlc2 with ⟨%α, %a, %P, #Hkey, #Hatt, Htk⟩
  imod srvRecv_alloc (GF := GF) κ ent.wq sc.maxRecv with ⟨%γq, HI, HE, Hr, Hc, Hrd⟩
  wp_apply (wp_operateHeaders t Svc Ps sc γ ctx cd fsl hs (DFrac.own 1) (srvRecvI κ ent.wq sc.maxRecv γq)
      (srvStE γq) iprop(True) iprop(attTicket α ∗ £ 1 ∗ £ 1)) $$ [Hsp Hfs HI HE Htk Hlc3 Hlc4]
    as %s %ok ⟨Hfs, (⟨%hok, Hsp, -⟩ | ⟨%hdisp, Hsp, #HHIE, Hown, HQd⟩)⟩
  · iframe HtS Hctx Hsp Hfs HI HE
    isplitr
    · ipureintro; exact hlow
    isplitr
    · iapply srvRecvI_close_law
    isplit
    · iframe Htk Hlc3 Hlc4
    · unfold srvFrameUpd
      iintro %o %dn %ho Hdn
      imod att_refuse ⊤ α _ (by simp) $$ Hatt Htk Hlc3 with #Href
      imodintro
      simp only [srvDataCount, Nat.add_zero]
      iframe Hdn
      cases o with
      | none => simp only [srvFrameOkOpt]; itrivial
      | some j =>
        simp only [srvFrameOkOpt, srvFrameOkAt]
        imodintro
        iintro -
        iexists (hfPairs hs), κ, α, ent
        iframe Hkey Href
  · -- not dispatched: drain the connection
    subst hok
    (try wp_auto)
    wp_apply (wp_drainReads t Svc Ps (grpcCliP Svc) sc γ _) $$ [Hrt] as -
    · iframe HtS Hrt
    (try wp_auto)
    iapply HΦ; itrivial
  -- dispatched: claim the attempt, dispatch the call, call `handle(s)`
  obtain ⟨rfl, hdisp⟩ := hdisp
  have hdisp' := hdisp
  obtain ⟨-, hperr, hherr, -⟩ := hdisp'
  (try wp_auto)
  icases HQd with ⟨Htk, Hlc3, Hlc4⟩
  imod att_claim ⊤ α _ (by simp) $$ Hatt Htk Hlc3 with HD
  imod srv_dispatch ent (hfPairs hs) κ a P hherr hperr $$ [HD Hlc4]
    with ⟨#Hci, Hfacts, Hrest, #Hdisp, #HMd⟩
  · iframe HD Hlc4
  wp_bind (App (Val #hf) (Val #s))
  iapply (wp_wand (Φ := fun v => iprop(⌜v = #()⌝))) $$ [Hh Hown Hr Hfacts Hrest]
  · iapply Hh
    unfold srvDispatched
    iexists (hfPairs hs), κ, α, ent, a, P, γq
    iframe Hkey HHIE Hown Hr Hci Hfacts Hrest Hdisp HMd
    ipureintro; exact ⟨hdisp, hlow⟩
  iintro %v %hv
  subst hv
  (try wp_auto)
  -- the reader's loop
  iclear Hfs Hsp
  ihave #HsH := srvStreamHIE_H s _ _ $$ HHIE
  iunfold srvStreamHIE at HHIE
  icases HHIE with ⟨%q, %cf, #Hq, #Hqi, -, -, #Hmu, -⟩
  ihave #Hsys := net.errnoOk_of_poll $$ Hpoll
  ihave #Hcp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hci0 := _root_.Perennial.context.isInit_access $$ Hcp
  icases Hci0 with ⟨-, -, -, -, -, ⟨%xc, #Hcan, -⟩, -, -⟩
  ihave #Hce := _root_.Perennial.context.isCtxErr_of_Canceled _ $$ Hcp Hcan
  ihave HI : (∃ (A : List (List w8)) (c x : List w8) (n : Nat) (b : Bool),
      "t" ∷ t_ptr ↦ t ∗ "s" ∷ s_ptr ↦ s ∗
      "Hrt" ∷ recvTokL (Gg := hG.goose_globalGS) sc.cn true (grpcCliP Svc)
        (clientPrefaceBytes ++ headFrame (hfPairs hs) ++ ((A.map dataFrame).flatten ++ c ++ x)) ∗
      "%Hinv" ∷ ⌜(∀ bs ∈ A, bs.length < 2 ^ 32) ∧ (c = [] ∨ c = closeFrame) ∧
        (x = [] ∨ x = cancelFrame) ∧ (b = true → c = closeFrame)⌝ ∗
      "Hc" ∷ dghostVar γq.c (DFrac.own (1 : Qp).half) n ∗
      "Hrd" ∷ dghostVar γq.rd (DFrac.own (1 : Qp).half) b ∗
      "Hn" ∷ (⌜n = A.length⌝ ∨ dghostVar γq.d DFrac.discard true) : IProp GF) $$ [t s Hrt Hc Hrd]
  · iexists [], [], [], 0, false
    simp only [List.map_nil, List.flatten_nil, List.append_nil]
    iframe t s Hrt Hc Hrd
    isplitr
    · ipureintro; simp
    ileft; ipureintro; rfl
  wp_for HI
  obtain ⟨hA, hc, hx, hb⟩ := Hinv
  ihave #Hraccl := wireReadAcc_recvTokL (GF := GF) sc.cn true (grpcCliP Svc)
    (clientPrefaceBytes ++ headFrame (hfPairs hs) ++ ((A.map dataFrame).flatten ++ c ++ x))
  wp_apply wp_readFrameKind sc.c sc.cn true sc.a sc.la sc.ra
      (fun got => recvTokL (Gg := hG.goose_globalGS) sc.cn true (grpcCliP Svc)
        ((clientPrefaceBytes ++ headFrame (hfPairs hs) ++ ((A.map dataFrame).flatten ++ c ++ x)) ++ got))
      iprop(True) _ _ _ $$ [Hrt] as %k %rerr (⟨%hre, Hrt⟩ | ⟨%hre, Hrt, #HrE, -⟩)
  · iframe Hca Hio Heof Hueof Hed Hraccl
    rw [List.append_nil]
    iexact Hrt
  rotate_left
  · -- the read failed: closeStream(connectionError{err.Error()}), return
    ihave #Hes := wireReadErr_errStr sc.la sc.ra _ _ _ rerr $$ [Hio Heof Hueof HrE]
    · iframe Hio Heof Hueof HrE
    iunfold net.errStr at Hes
    icases Hes with ⟨%ii, %hii, #Hem⟩
    ihave #Hm := Hem $$ Hsys
    subst hii
    iunfold _root_.Perennial.fmt.stringMethodSpec at Hm
    (try wp_auto)
    wp_apply Hm as %str
    (try wp_auto)
    wp_apply wp_closeStream $$ []
    · iframe HsH
      ipureintro; exact Or.inl ⟨str, rfl⟩
    wp_for_post
    iapply HΦ; itrivial
  subst hre
  wp_auto_lc 1
  have hR : (clientPrefaceBytes ++ headFrame (hfPairs hs) ++ ((A.map dataFrame).flatten ++ c ++ x)) ++ [k] =
      clientPrefaceBytes ++ headFrame (hfPairs hs) ++ ((A.map dataFrame).flatten ++ c ++ x ++ [k]) := by
    simp
  icases recvTokL_proto (Gg := hG.goose_globalGS) sc.cn true (grpcCliP Svc) _ $$ Hrt with ⟨Hrt, Hpp⟩
  imod (lc_fupd_elim_later (PROP := IProp GF) (E := ⊤)) $$ Hlc1 Hpp with #Hpp
  rw [hR]
  ihave %hnext := cli_read_next Svc sc.cn (hfPairs hs) A c x k hok hA hc hx $$ Hpp
  by_cases hk2 : k = W8 2
  · -- a data frame
    subst hk2
    obtain ⟨rfl, rfl⟩ := hnext.1 (Or.inl rfl)
    rw [decide_eq_true rfl]
    (try wp_auto)
    ihave #Hraccd := wireReadAcc_recvTokL (GF := GF) sc.cn true (grpcCliP Svc)
      (clientPrefaceBytes ++ headFrame (hfPairs hs) ++ ((A.map dataFrame).flatten ++ [] ++ [] ++ [W8 2]))
    wp_apply wp_readData sc.c sc.cn true sc.a sc.la sc.ra sc.maxRecv
        (fun got => recvTokL (Gg := hG.goose_globalGS) sc.cn true (grpcCliP Svc)
          ((clientPrefaceBytes ++ headFrame (hfPairs hs) ++ ((A.map dataFrame).flatten ++ [] ++ [] ++ [W8 2]))
            ++ got))
        iprop(True) _ _ _ $$ [Hrt] as %mv %derr (⟨%bs, %hd, Hrt, Hdat⟩ | ⟨%got, %hne, Hrt, #HrE, -⟩)
    · iframe Hca Hio Heof Hueof Hed Hraccd Hbin
      rw [List.append_nil (clientPrefaceBytes ++ headFrame (hfPairs hs) ++
        ((A.map dataFrame).flatten ++ [] ++ [] ++ [W8 2]))]
      iexact Hrt
    rotate_left
    · ihave #Hes := wireReadErr_errStr sc.la sc.ra _ _ _ derr $$ [Hio Heof Hueof HrE]
      · iframe Hio Heof Hueof HrE
      iunfold net.errStr at Hes
      icases Hes with ⟨%ii, %hii, #Hem⟩
      ihave #Hm := Hem $$ Hsys
      subst hii
      iunfold _root_.Perennial.fmt.stringMethodSpec at Hm
      (try wp_auto)
      wp_apply Hm as %str
      (try wp_auto)
      wp_apply wp_closeStream $$ []
      · iframe HsH
        ipureintro; exact Or.inl ⟨str, rfl⟩
      wp_for_post
      iapply HΦ; itrivial
    obtain ⟨rfl, hme, hhl, hhb⟩ := hd
    wp_auto_lc 1
    icases recvTokL_proto (Gg := hG.goose_globalGS) sc.cn true (grpcCliP Svc) _ $$ Hrt with ⟨Hrt, Hpp2⟩
    imod (lc_fupd_elim_later (PROP := IProp GF) (E := ⊤)) $$ Hlc1 Hpp2 with #Hpp2
    have hRd : (clientPrefaceBytes ++ headFrame (hfPairs hs) ++ ((A.map dataFrame).flatten ++ [] ++ [] ++ [W8 2]))
        ++ (mv.hdr'.arr ++ bs) = clientPrefaceBytes ++ headFrame (hfPairs hs) ++
          ((A.map dataFrame).flatten ++ frameData :: (mv.hdr'.arr ++ bs)) := by
      simp [frameData]
    rw [hRd]
    icases cli_read_rawData Svc sc.cn (hfPairs hs) A mv.hdr'.arr bs hok hA hhl hhb $$ Hpp2
      with ⟨%hrd, %κ', %ent', #Hh', %m', #Hup, %henc⟩
    obtain ⟨hhdr, hbl⟩ := hrd
    icases callHeadIs_agree Svc sc.cn (hfPairs hs) (hfPairs hs) κ κ' ent ent' $$ [Hh'] with %hag
    · iframe Hhead Hh'
    obtain ⟨-, rfl, rfl⟩ := hag
    have hRd2 : clientPrefaceBytes ++ headFrame (hfPairs hs) ++
          ((A.map dataFrame).flatten ++ frameData :: (mv.hdr'.arr ++ bs)) =
        clientPrefaceBytes ++ headFrame (hfPairs hs) ++ (((A ++ [bs]).map dataFrame).flatten ++ [] ++ []) := by
      rw [hhdr]; simp [dataFrame]
    rw [hRd2]
    have hA' : ∀ b' ∈ A ++ [bs], b'.length < 2 ^ 32 := by
      intro b' hm; simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact hA b' hm
      · exact hbl
    have hbf : b = false := by
      cases b with
      | false => rfl
      | true => exact absurd (hb rfl) (by simp [closeFrame])
    subst hbf
    icases Hmu with ⟨%γHmu, #Hmu⟩
    wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
    iunfold srvStateLk at HR
    icases HR with ⟨%st, Hst, HE⟩
    (try wp_auto)
    by_cases h2 : st = W32 2
    · ihave %hbt := srvStE_readDone γq st false h2 $$ [HE Hrd]
      · iframe HE Hrd
      cases hbt
    rw [decide_eq_false h2]
    (try wp_auto)
    by_cases h3 : st = W32 3
    · -- done: the item is dropped
      subst h3
      ihave ⟨#Hd, HE⟩ := srvStE_done_lb γq $$ HE
      rw [decide_eq_true rfl]
      (try wp_auto)
      wp_apply wp_Unlock $$ [$Hmu $Hlk Hst HE]
      · inext
        iunfold srvStateLk
        iexists (W32 3)
        iframe
      (try wp_auto)
      wp_for_post
      iframe
      iexists A ++ [bs], [], [], n, false
      iframe
      isplitr
      · ipureintro; exact ⟨hA', Or.inl rfl, Or.inl rfl, by simp⟩
      iright; iexact Hd
    · icases Hn with (%hn | #Hd)
      rotate_left
      · ihave %h3' := srvStE_done γq st $$ [HE Hd]
        · iframe HE Hd
        exact absurd h3' h3
      subst hn
      rw [decide_eq_false h3]
      (try wp_auto)
      wp_apply wp_Unlock $$ [$Hmu $Hlk Hst HE]
      · inext
        iunfold srvStateLk
        iexists st
        iframe
      (try wp_auto)
      wp_apply (wp_put q (srvRecvI κ ent.wq sc.maxRecv γq) mv
          (dghostVar γq.c (DFrac.own (1 : Qp).half) (A.length + 1))) $$ [Hc Hdat] as Hc
      · iframe Hqi
        iapply srvRecvI_put_data κ ent.wq sc.maxRecv γq A.length mv $$ [Hc Hdat]
        iframe Hc
        unfold srvDataItemOk
        isplitr
        · ipureintro; exact hme
        iexists m', bs
        iframe Hup Hdat
        ipureintro; exact ⟨henc, hhdr⟩
      (try wp_auto)
      wp_for_post
      iframe
      iexists A ++ [bs], [], [], A.length + 1, false
      iframe
      isplitr
      · ipureintro; exact ⟨hA', Or.inl rfl, Or.inl rfl, by simp⟩
      ileft; ipureintro; simp
  rw [decide_eq_false hk2]
  (try wp_auto)
  by_cases hk3 : k = W8 3
  · -- the client's close
    subst hk3
    obtain ⟨rfl, rfl⟩ := hnext.1 (Or.inr rfl)
    rw [decide_eq_true rfl]
    (try wp_auto)
    have hRc : clientPrefaceBytes ++ headFrame (hfPairs hs) ++ ((A.map dataFrame).flatten ++ [] ++ [] ++ [W8 3]) =
        clientPrefaceBytes ++ headFrame (hfPairs hs) ++ ((A.map dataFrame).flatten ++ closeFrame) := by
      simp [closeFrame, frameClose]
    rw [hRc]
    icases cli_read_close Svc sc.cn (hfPairs hs) A hok hA $$ Hpp with ⟨%κ', %ent', #Hh', %L, #Hcl, -, %hL⟩
    icases callHeadIs_agree Svc sc.cn (hfPairs hs) (hfPairs hs) κ κ' ent ent' $$ [Hh'] with %hag
    · iframe Hhead Hh'
    obtain ⟨-, rfl, rfl⟩ := hag
    icases Hmu with ⟨%γHmu, #Hmu⟩
    wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
    iunfold srvStateLk at HR
    icases HR with ⟨%st, Hst, HE⟩
    (try wp_auto)
    by_cases h0 : st = W32 0
    · subst h0
      rw [decide_eq_true rfl]
      icases Hn with (%hn | #Hd)
      rotate_left
      · ihave %h3' := srvStE_done γq (W32 0) $$ [HE Hd]
        · iframe HE Hd
        exact absurd h3' (by decide)
      subst hn
      imod srvStE_setReadDone γq b $$ [HE Hrd] with ⟨HE, Hrd⟩
      · iframe HE Hrd
      rw [show google_golang_org.grpc.streamReadDone = #(W32 2) from rfl]
      (try wp_auto)
      wp_apply (wp_put q (srvRecvI κ ent.wq sc.maxRecv γq) _
          (dghostVar γq.c (DFrac.own (1 : Qp).half) A.length)) $$ [Hc] as Hc
      · iframe Hqi
        iapply srvRecvI_put_end κ ent.wq sc.maxRecv γq A.length _ $$ [Hc]
        iframe Hc
        unfold srvEndItemOk
        ileft
        iframe Heof
        iexists L
        iframe Hcl
        ipureintro; exact hL
      (try wp_auto)
      wp_apply wp_Unlock $$ [$Hmu $Hlk Hst HE]
      · inext
        iunfold srvStateLk
        iexists _
        iframe
      (try wp_auto)
      wp_for_post
      rw [← List.append_nil ((A.map dataFrame).flatten ++ closeFrame)]
      iframe
      iexists A, closeFrame, [], A.length, true
      iframe
      isplitr
      · ipureintro; exact ⟨hA, Or.inr rfl, Or.inl rfl, fun _ => rfl⟩
      ileft; ipureintro; rfl
    · rw [decide_eq_false h0]
      (try wp_auto)
      wp_apply wp_Unlock $$ [$Hmu $Hlk Hst HE]
      · inext
        iunfold srvStateLk
        iexists st
        iframe
      (try wp_auto)
      wp_for_post
      rw [← List.append_nil ((A.map dataFrame).flatten ++ closeFrame)]
      iframe
      iexists A, closeFrame, [], n, b
      iframe
      ipureintro; exact ⟨hA, Or.inr rfl, Or.inl rfl, fun _ => rfl⟩
  rw [decide_eq_false hk3]
  (try wp_auto)
  by_cases hk4 : k = W8 4
  · -- the client's cancel
    subst hk4
    obtain rfl := hnext.2 rfl
    rw [decide_eq_true rfl]
    (try wp_auto)
    wp_apply wp_contextErr $$ [] as %e ⟨%he, -, -⟩
    · iright; iexact Hce
    (try wp_auto)
    wp_apply wp_closeStream $$ []
    · iframe HsH
      ipureintro; exact he.1
    (try wp_auto)
    wp_for_post
    iframe
    iexists A, c, cancelFrame, n, b
    have hRx : clientPrefaceBytes ++ headFrame (hfPairs hs) ++ ((A.map dataFrame).flatten ++ c ++ [] ++ [W8 4]) =
        clientPrefaceBytes ++ headFrame (hfPairs hs) ++ ((A.map dataFrame).flatten ++ c ++ cancelFrame) := by
      simp [cancelFrame, frameCancel]
    rw [hRx]
    iframe
    ipureintro; exact ⟨hA, hc, Or.inr rfl, hb⟩
  -- anything else: a malformed frame
  rw [decide_eq_false hk4]
  (try wp_auto)
  wp_apply Hmfe
  (try wp_auto)
  wp_apply wp_closeStream $$ []
  · iframe HsH
    ipureintro; exact Or.inl ⟨_, rfl⟩
  wp_for_post
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
