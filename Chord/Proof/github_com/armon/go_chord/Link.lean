/- Lean-first (no Rocq counterpart).

go-chord's linked results: each cross-package spec (`Chord/Spec/github_com/armon/go_chord/`) from its
proof, with its callees' specs linked in as the proofs are written (phase 3,
`notes/chord-plain-plan.md` §6).
-/
module

public import Perennial.Proof.crypto.internal.boring.Link
public import Chord.Proof.github_com.armon.go_chord.DefaultConfig
public import Chord.Proof.github_com.armon.go_chord.InitTCPTransport
public import Chord.Proof.github_com.armon.go_chord.Create
public import Chord.Proof.github_com.armon.go_chord.Join
public import Chord.Proof.github_com.armon.go_chord.Ring__Lookup
public import Chord.Proof.github_com.armon.go_chord.Ring__Leave
public import Chord.Proof.github_com.armon.go_chord.Ring__init
public import Chord.Proof.github_com.armon.go_chord.Ring__setLocalSuccessors
public import Chord.Proof.github_com.armon.go_chord.Ring__schedule
public import Chord.Proof.github_com.armon.go_chord.Ring__nearestVnode
public import Chord.Proof.github_com.armon.go_chord.Ring__stopVnodes
public import Chord.Proof.github_com.armon.go_chord.Ring__stopDelegate
public import Chord.Proof.github_com.armon.go_chord.localVnode__FindSuccessors
public import Chord.Proof.github_com.armon.go_chord.localVnode__stabilize
public import Chord.Proof.github_com.armon.go_chord.localVnode__leave
public import Chord.Proof.github_com.armon.go_chord.mergeErrors
public import Chord.Proof.github_com.armon.go_chord.min
public import Chord.Proof.github_com.armon.go_chord.localVnode__schedule
public import Chord.Proof.github_com.armon.go_chord.Ring__shutdownCh
public import Chord.Proof.github_com.armon.go_chord.randStabilize
public import Chord.Proof.github_com.armon.go_chord.localVnode__checkNewSuccessor
public import Chord.Proof.github_com.armon.go_chord.localVnode__notifySuccessor
public import Chord.Proof.github_com.armon.go_chord.localVnode__fixFingerTable
public import Chord.Proof.github_com.armon.go_chord.localVnode__checkPredecessor
public import Chord.Proof.time.AfterFuncTok
public import Chord.Proof.log.PrintfOk
public import Perennial.Proof.log.Link
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__ListVnodes
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__FindSuccessors
public import Chord.Proof.github_com.armon.go_chord.nearestVnodeToKey
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__listen
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__reapOld
public import Net.Proof.net.Listen
public import Chord.Proof.crypto.sha1.New
public import Chord.Proof.crypto.sha1.digest__Size
public import Chord.Proof.crypto.sha1.digest__Sum
public import Chord.Proof.github_com.armon.go_chord.putInt
public import Chord.Proof.github_com.armon.go_chord.putBytes
public import Chord.Proof.github_com.armon.go_chord.putString
public import Chord.Proof.github_com.armon.go_chord.putVnode
public import Chord.Proof.github_com.armon.go_chord.newDecoder
public import Chord.Proof.github_com.armon.go_chord.decoder__getInt
public import Chord.Proof.github_com.armon.go_chord.decoder__getBytes
public import Chord.Proof.github_com.armon.go_chord.decoder__getString
public import Chord.Proof.github_com.armon.go_chord.decoder__getBool
public import Chord.Proof.github_com.armon.go_chord.decoder__getVnode
public import Chord.Proof.github_com.armon.go_chord.decoder__getVnodes
public import Chord.Proof.github_com.armon.go_chord.decoder__getError
public import Chord.Proof.github_com.armon.go_chord.decoder__done
public import Chord.Proof.github_com.armon.go_chord.readFull
public import Chord.Proof.github_com.armon.go_chord.readFrame
public import Chord.Proof.github_com.armon.go_chord.writeFrame
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__getConn
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__returnConn
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__setupConn
public import Net.Proof.net.DialTimeout
public import Net.Proof.net.TCPConn__SetNoDelay
public import Net.Proof.net.TCPConn__SetKeepAlive
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__call
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__callVnodes
public import Chord.Proof.errors.NewOk
public import Net.Proof.net.Conn__Close
public import Perennial.Proof.time.Link
public import Perennial.Proof.sync.atomic.Link
public import Net.Proof.net.Conn__Read
public import Net.Proof.net.Conn__Write
public import Perennial.Proof.github_com.tchajed.marshal.Link
public import Perennial.Proof.crypto.sha1.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.bytes.Link
public import Perennial.Proof.sync.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace EtcdGrove.chord

open github_com.armon.go_chord

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : Net.NetProtoGS]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

-- the library gaps (`notes/chord-gochord-notes.md`, §3)
theorem wp_sha1_New : crypto.sha1.New.spec (GF := GF) (hG := hG) :=
  crypto.sha1.New.wp_proof crypto.sha1.digest.wp_Reset
theorem wp_sha1_digest_Size : crypto.sha1.digest.Size.spec (GF := GF) (hG := hG) :=
  crypto.sha1.digest.Size.wp_proof
theorem wp_sha1_digest_Sum : crypto.sha1.digest.Sum.spec (GF := GF) (hG := hG) :=
  crypto.sha1.digest.Sum.wp_proof crypto.internal.boring.wp_Unreachable crypto.sha1.digest.wp_checkSum

theorem wp_errors_NewOk : errors.NewOk.spec (GF := GF) (hG := hG) := errors.NewOk.wp_proof

-- the codec and the transport
theorem wp_putInt : putInt.spec (GF := GF) (hG := hG) := putInt.wp_proof github_com.tchajed.marshal.wp_WriteInt
theorem wp_putBytes : putBytes.spec (GF := GF) (hG := hG) :=
  putBytes.wp_proof github_com.tchajed.marshal.wp_WriteLenPrefixedBytes
theorem wp_putString : putString.spec (GF := GF) (hG := hG) :=
  putString.wp_proof github_com.tchajed.marshal.wp_WriteLenPrefixedBytes
theorem wp_putVnode : putVnode.spec (GF := GF) (hG := hG) :=
  putVnode.wp_proof wp_putInt wp_putBytes wp_putString
theorem wp_newDecoder : newDecoder.spec (GF := GF) (hG := hG) := newDecoder.wp_proof
theorem wp_decoder_getInt : decoder.getInt.spec (GF := GF) (hG := hG) :=
  decoder.getInt.wp_proof github_com.tchajed.marshal.wp_ReadInt
theorem wp_decoder_getBytes : decoder.getBytes.spec (GF := GF) (hG := hG) :=
  decoder.getBytes.wp_proof github_com.tchajed.marshal.wp_ReadBytesCopy wp_decoder_getInt
theorem wp_decoder_getString : decoder.getString.spec (GF := GF) (hG := hG) :=
  decoder.getString.wp_proof wp_decoder_getBytes
theorem wp_decoder_getBool : decoder.getBool.spec (GF := GF) (hG := hG) :=
  decoder.getBool.wp_proof wp_decoder_getInt
theorem wp_decoder_getVnode : decoder.getVnode.spec (GF := GF) (hG := hG) :=
  decoder.getVnode.wp_proof wp_decoder_getBool wp_decoder_getBytes wp_decoder_getString
theorem wp_decoder_getVnodes : decoder.getVnodes.spec (GF := GF) (hG := hG) :=
  decoder.getVnodes.wp_proof wp_decoder_getInt wp_decoder_getVnode
theorem wp_decoder_getError : decoder.getError.spec (GF := GF) (hG := hG) :=
  decoder.getError.wp_proof wp_errors_NewOk wp_decoder_getBool wp_decoder_getString
theorem wp_decoder_done : decoder.done.spec (GF := GF) (hG := hG) := decoder.done.wp_proof
theorem wp_readFull : readFull.spec (GF := GF) (hG := hG) := readFull.wp_proof net.Conn.Read.wp_proof
theorem wp_readFrame : readFrame.spec (GF := GF) (hG := hG) :=
  readFrame.wp_proof wp_readFull github_com.tchajed.marshal.wp_ReadInt
theorem wp_writeFrame : writeFrame.spec (GF := GF) (hG := hG) :=
  writeFrame.wp_proof net.Conn.Write.wp_proof wp_putInt github_com.tchajed.marshal.wp_WriteBytes
theorem wp_TCPTransport_setupConn : TCPTransport.setupConn.spec (GF := GF) (hG := hG) :=
  TCPTransport.setupConn.wp_proof net.TCPConn.SetNoDelay.wp_proof net.TCPConn.SetKeepAlive.wp_proof
/-- Over the clock extension, as `wp_TCPTransport_returnConn` (H3). -/
theorem wp_TCPTransport_getConn :
    TCPTransport.getConn.spec (GF := GF) (hG := hG) :=
  TCPTransport.getConn.wp_proof time.wp_Now fmt.wp_Errorf sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
    sync.atomic.wp_LoadInt32 net.Conn.Read.wp_proofLc net.Conn.Close.wp_proof net.DialTimeout.wp_proof
    wp_TCPTransport_setupConn
/-- Over the clock extension (`time.Now`): not yet in the chain to the cross-package results, whose
link (`chordnet/Link.lean`'s section) has no clock instances (H3, `notes/hub-requests.md`). -/
theorem wp_TCPTransport_returnConn :
    TCPTransport.returnConn.spec (GF := GF) (hG := hG) :=
  TCPTransport.returnConn.wp_proof time.wp_Now sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
    sync.atomic.wp_LoadInt32 net.Conn.Close.wp_proof
/-- `call`, linked over the clock extension (`time.After`, and `getConn`/`returnConn`'s `time.Now`). -/
theorem wp_TCPTransport_call_clock :
    TCPTransport.call.spec (GF := GF) (hG := hG) :=
  TCPTransport.call.wp_proof time.wp_After fmt.wp_Errorf net.Conn.Close.wp_proof
    wp_TCPTransport_getConn wp_TCPTransport_returnConn wp_writeFrame wp_readFrame
/-- H3 applied: the link sections have the clock instances. -/
theorem wp_TCPTransport_call : TCPTransport.call.spec (GF := GF) (hG := hG) :=
  wp_TCPTransport_call_clock
theorem wp_TCPTransport_callVnodes : TCPTransport.callVnodes.spec (GF := GF) (hG := hG) :=
  TCPTransport.callVnodes.wp_proof wp_TCPTransport_call wp_newDecoder wp_decoder_getVnodes
    wp_decoder_getError wp_decoder_done

-- go-chord's internal functions
theorem wp_Ring_init : Ring.init.spec (GF := GF) (hG := hG) := Ring.init.wp_proof
theorem wp_min : min.spec (GF := GF) (hG := hG) := min.wp_proof
theorem wp_Ring_setLocalSuccessors : Ring.setLocalSuccessors.spec (GF := GF) (hG := hG) :=
  Ring.setLocalSuccessors.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock wp_min
theorem wp_time_AfterFuncTok : time.AfterFunc.specTok (GF := GF) (hG := hG) :=
  time.AfterFunc.wp_proofTok time.wp_when time.wp_newTimer
theorem wp_log_PrintfOk : log.PrintfOk.spec (GF := GF) (hG := hG) := log.PrintfOk.wp_proof
theorem wp_randStabilize : randStabilize.spec (GF := GF) (hG := hG) := randStabilize.wp_proof
theorem wp_Ring_shutdownCh : Ring.shutdownCh.spec (GF := GF) (hG := hG) :=
  Ring.shutdownCh.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
theorem wp_localVnode_checkNewSuccessor : localVnode.checkNewSuccessor.spec (GF := GF) (hG := hG) :=
  localVnode.checkNewSuccessor.wp_proof
theorem wp_localVnode_notifySuccessor : localVnode.notifySuccessor.spec (GF := GF) (hG := hG) :=
  localVnode.notifySuccessor.wp_proof
theorem wp_localVnode_fixFingerTable : localVnode.fixFingerTable.spec (GF := GF) (hG := hG) :=
  localVnode.fixFingerTable.wp_proof
theorem wp_localVnode_checkPredecessor : localVnode.checkPredecessor.spec (GF := GF) (hG := hG) :=
  localVnode.checkPredecessor.wp_proof
/-- `stabilize` from `schedule`, a later away (the half of the Löb induction `schedule`'s proof uses). -/
theorem wp_localVnode_stabilizeL : localVnode.stabilize.specL (GF := GF) (hG := hG) :=
  localVnode.stabilize.wp_proofL sync.Mutex.wp_Lock sync.Mutex.wp_Unlock time.wp_Now wp_log_PrintfOk
    wp_Ring_shutdownCh wp_localVnode_checkNewSuccessor wp_localVnode_notifySuccessor
    wp_localVnode_fixFingerTable wp_localVnode_checkPredecessor
theorem wp_localVnode_schedule : localVnode.schedule.spec (GF := GF) (hG := hG) :=
  localVnode.schedule.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock wp_randStabilize
    wp_time_AfterFuncTok wp_localVnode_stabilizeL
theorem wp_Ring_schedule : Ring.schedule.spec (GF := GF) (hG := hG) :=
  Ring.schedule.wp_proof wp_localVnode_schedule
theorem wp_Ring_nearestVnode : Ring.nearestVnode.spec (GF := GF) (hG := hG) := Ring.nearestVnode.wp_proof
  bytes.wp_Compare
theorem wp_Ring_stopVnodes : Ring.stopVnodes.spec (GF := GF) (hG := hG) := Ring.stopVnodes.wp_proof
  sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
theorem wp_Ring_stopDelegate : Ring.stopDelegate.spec (GF := GF) (hG := hG) := Ring.stopDelegate.wp_proof
theorem wp_localVnode_FindSuccessors : localVnode.FindSuccessors.spec (GF := GF) (hG := hG) := localVnode.FindSuccessors.wp_proof
/-- `stabilize`'s spec, from `wp_localVnode_stabilizeL` and `schedule`'s (Löb induction, closed). -/
theorem wp_localVnode_stabilize : localVnode.stabilize.spec (GF := GF) (hG := hG) := by
  intro ok lv
  iintro %Φ Hpre HΦ
  ihave #H := wp_localVnode_stabilizeL ok lv $$ []
  · inext
    iapply (localVnode.scheduleI_holds sync.Mutex.wp_Lock sync.Mutex.wp_Unlock wp_randStabilize
      wp_time_AfterFuncTok wp_localVnode_stabilizeL ok)
  iapply H $$ Hpre HΦ
theorem wp_localVnode_leave : localVnode.leave.spec (GF := GF) (hG := hG) := localVnode.leave.wp_proof
theorem wp_mergeErrors : mergeErrors.spec (GF := GF) (hG := hG) := mergeErrors.wp_proof fmt.wp_Errorf
theorem wp_TCPTransport_ListVnodes : TCPTransport.ListVnodes.spec (GF := GF) (hG := hG) :=
  TCPTransport.ListVnodes.wp_proof wp_TCPTransport_callVnodes wp_putInt wp_putString
theorem wp_TCPTransport_FindSuccessors : TCPTransport.FindSuccessors.spec (GF := GF) (hG := hG) :=
  TCPTransport.FindSuccessors.wp_proof wp_TCPTransport_callVnodes wp_putInt wp_putVnode wp_putBytes
theorem wp_nearestVnodeToKey : nearestVnodeToKey.spec (GF := GF) (hG := hG) := nearestVnodeToKey.wp_proof
  bytes.wp_Compare

theorem wp_DefaultConfig : DefaultConfig.spec (GF := GF) (hG := hG) := DefaultConfig.wp_proof
theorem wp_TCPTransport_listen : TCPTransport.listen.spec (GF := GF) (hG := hG) :=
  TCPTransport.listen.wp_proof
theorem wp_TCPTransport_reapOld : TCPTransport.reapOld.spec (GF := GF) (hG := hG) :=
  TCPTransport.reapOld.wp_proof
theorem wp_InitTCPTransport : InitTCPTransport.spec (GF := GF) (hG := hG) :=
  InitTCPTransport.wp_proof net.Listen.wp_proof wp_TCPTransport_listen wp_TCPTransport_reapOld
theorem wp_Create : Create.spec (GF := GF) (hG := hG) :=
  Create.wp_proof wp_sha1_New wp_sha1_digest_Size wp_Ring_init wp_Ring_setLocalSuccessors
    wp_Ring_schedule
theorem wp_Join : Join.spec (GF := GF) (hG := hG) :=
  Join.wp_proof fmt.wp_Errorf wp_sha1_New wp_sha1_digest_Size wp_TCPTransport_ListVnodes
    wp_TCPTransport_FindSuccessors wp_nearestVnodeToKey wp_Ring_init wp_localVnode_stabilize
    sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
theorem wp_Ring_Lookup : Ring.Lookup.spec (GF := GF) (hG := hG) :=
  Ring.Lookup.wp_proof fmt.wp_Errorf wp_sha1_New crypto.sha1.digest.wp_Write wp_sha1_digest_Sum
    wp_Ring_nearestVnode wp_localVnode_FindSuccessors
theorem wp_Ring_Leave : Ring.Leave.spec (GF := GF) (hG := hG) :=
  Ring.Leave.wp_proof wp_Ring_stopVnodes wp_Ring_stopDelegate wp_localVnode_leave wp_mergeErrors

end link

end EtcdGrove.chord

end Perennial
