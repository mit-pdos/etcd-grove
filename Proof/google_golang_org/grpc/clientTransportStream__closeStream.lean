/-
The proof of `grpc.clientTransportStream.closeStream`
(`Spec/google_golang_org/grpc/clientTransportStream__closeStream.lean`): under `s.mu`, the caller's
update at the state read (not done), the end item through the queue's update, the header channel
closed with `recvCompress` frozen, the `done` channel closed with `γ.en` set; under `s.wmu`, the
cancel frame (the head arm's protocol fact with a cancel at the end, `cliSent_P`, or nothing at a
closed end; the bare-preface arm is excluded by `cliRstOk`) and the connection's close, which leaves
the wire lock in its closed arm.
-/
module

public import Spec.google_golang_org.grpc.clientTransportStream__closeStream
public import Spec.google_golang_org.grpc.recvQueue__put
public import Spec.google_golang_org.grpc.ClientConn__removeStream
public import Net.Spec.net.Conn__Write
public import Net.Spec.net.Conn__Close
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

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

theorem grpc.clientTransportStream.closeStream.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_put : grpc.recvQueue.put.spec (GF := GF) (hG := hG))
    (wp_Write : net.Conn.Write.spec (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG))
    (wp_removeStream : grpc.ClientConn.removeStream.spec (GF := GF) (hG := hG)) :
    grpc.clientTransportStream.closeStream.spec (GF := GF) (hG := hG) := by
  intro s cs Svc Pc fs κ ent γ E I err rst st md M
  wp_start as ⟨#Hs, #Hrst, Hmd, HU⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold cliStreamH at Hs
  icases Hs with ⟨%γc, %addrs, %ics, %dopts, %Ok, #Hcc, #Hconn, #Hctx, #Hmeth, #Hmax, #Hrecv,
    #Hhch, #Hdch, #Hca, #Hcis, #Hq, #Hcore, #Hbh, #Hbd, #Hwmu, #Hmu⟩
  iunfold cliStateMu at Hmu
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold cliStateLk at HR
  icases HR with ⟨%σ, H1, H2, H3, H4, H5, H6, H7, H8, H9, Hch, HE⟩
  (try wp_auto)
  by_cases hd : σ.state = W32 3
  · rw [decide_eq_true hd]
    (try wp_auto)
    wp_apply wp_Unlock $$ [$Hmu $Hlk H1 H2 H3 H4 H5 H6 H7 H8 H9 Hch HE]
    · inext
      iunfold cliStateLk
      iexists σ
      dsimp only
      iframe
    (try wp_auto)
    iapply HΦ
    itrivial
  rw [decide_eq_false hd]
  rw [show google_golang_org.grpc.streamDone = #(W32 3) from rfl]
  (try wp_auto)
  wp_apply wp_cliMd_len md M $$ Hmd as ⟨Hmd, %Hsz⟩
  (try wp_auto)
  have hsZ : sint.Z (W64 (M.size : Int)) = (M.size : Int) := by word
  have hz : sint.Z (W64 0) = 0 := by word
  rw [hsZ, hz]
  imod HU $$ %σ %hd HE Hmd with ⟨HE, HI⟩
  by_cases hpos : 0 < M.size
  all_goals first
    | rw [decide_eq_true (show (0 : Int) < M.size by omega)]
    | rw [decide_eq_false (show ¬ (0 : Int) < M.size by omega)]
  all_goals (try wp_auto)
  all_goals cases err
  all_goals (try wp_auto)
  all_goals (first
    | (icases HI with (%hn | HI)
       · exact absurd hn (by simp)
       (try wp_auto)
       wp_apply wp_put cs.q I (endItem _) $$ [$Hq HI]
       · iexact HI
       (try wp_auto))
    | skip)
  all_goals iunfold cliChans at Hch
  all_goals simp only [hd, ↓reduceIte]
  all_goals icases Hch with ⟨Hhc, Hdbc, Hen⟩
  all_goals icases cliRstOk_live γ rst $$ [$Hen $Hrst] with ⟨Hen, #Hrst⟩
  all_goals (cases hb : σ.hcc <;>
    (try simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]))
  all_goals (first
    | (icases Hhc with ⟨⟨%v, Hrc⟩, Hbc⟩
       ipersist Hrc
       (try wp_auto)
       wp_apply wp_broadcast_chan_close cs.hch γ.hch (cliHdrP s) $$ [Hbc] as Hhc
       · iframe Hbc
         imodintro
         iunfold cliHdrP; iexists v; iexact Hrc
       (try wp_auto))
    | (try wp_auto))
  all_goals (wp_apply wp_broadcast_chan_close cs.dch γ.dch iprop(True) $$ [Hdbc] as Hdbc
             · iframe Hdbc; imodintro; itrivial)
  all_goals imod dghostVar_update true γ.en false $$ Hen with Hen
  all_goals imod dghostVar_persist γ.en 1 true $$ Hen with #Hen
  all_goals (try wp_auto)
  all_goals (wp_apply wp_Unlock $$ [$Hmu $Hlk H1 H2 H3 H4 H5 H6 H7 H8 H9 HE Hhc Hdbc]
             · inext
               iunfold cliStateLk
               iexists (cliEndSt σ st (if 0 < M.size then md else σ.trl))
               dsimp only
               iunfold cliChans
               simp only [cliEndSt, hb, hpos, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.or_false,
                 Bool.or_true]
               iframe
               iexact Hen)
  all_goals (try wp_auto)
  all_goals icases Hwmu with ⟨%γHwmu, #Hwmu⟩
  all_goals (wp_apply wp_Lock $$ [$Hwmu] as ⟨Hwlk, HW⟩)
  all_goals iunfold cliWireLk at HW
  all_goals icases HW with ⟨%W, %up, %cw, Hsend, Hup, Hcw, Harm⟩
  all_goals (try wp_auto)
  all_goals cases rst
  all_goals (first
    | (icases Hrst with (%hr | #Hhd)
       · cases hr
       ihave #Hacc := cliWire_cancel_acc Svc Pc cs.cn fs κ ent γ W up cw $$ [Harm]
       · iframe Harm Hhd
       ihave #Hpoll := _root_.Perennial.net.connAt_poll _ _ _ _ _ _ $$ Hca
       ihave ⟨%edl, #Hed⟩ := internal.poll.errDeadlineExceeded_of_pkgInit $$ Hpoll
       (try wp_auto)
       wp_apply (wp_slice_literal (V := w8) (l := cancelFrame)); isplitr; (· ipureintro; rfl)
       iintro %sl ⟨Hsl, -⟩
       (try wp_auto)
       wp_apply wp_Write cs.c cs.cn false cs.a cs.la cs.ra _ cancelFrame (DFrac.own 1)
           (interface.mkOk (go.GoType.PointerType internal.poll.DeadlineExceededError.ty) #edl)
           (writeP (Gg := hG.goose_globalGS) cs.cn false Pc W)
           $$ [Hsl Hsend] as %nw %werr ⟨%wr, %res, Htok, -, -, -⟩
       · iframe Hsl
         iframe #
         iapply writeP_init $$ Hsend
       iunfold writeP at Htok
       irename Htok => Hsend
       (try wp_auto))
    | (try wp_auto))
  all_goals
    wp_apply (wp_Close cs.c cs.cn false cs.a cs.la cs.ra
        (fun _ => endClosedLb (Gg := hG.goose_globalGS) cs.cn false)) $$ [] as %cerr ⟨%cres, #Hcl, -⟩
    · iframe Hca
      imod close_closed_au (Gg := hG.goose_globalGS) cs.cn false $$ Hcis with ⟨%st0, %d, Hend, Hdir, Hk⟩
      imodintro
      iexists st0, d
      iframe Hend Hdir
      iintro %cres %st' %d' %hco Hend Hdir
      imod Hk $$ %cres %st' %d' %hco Hend Hdir with ⟨-, Hc⟩
      imodintro
      iexact Hc
    (try wp_auto)
    wp_apply wp_Unlock $$ [$Hwmu $Hwlk Hsend Hup Hcw]
    · inext
      iunfold cliWireLk
      iexists _, up, cw
      iframe Hsend Hup Hcw
      iright; iright; iexact Hcl
    (try wp_auto)
    wp_apply wp_removeStream cs.cc γc addrs ics dopts Ok s $$ [$Hcore]
    (try wp_auto)
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
