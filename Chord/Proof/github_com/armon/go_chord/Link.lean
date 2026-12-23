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
public import Net.Proof.net.TCPListener__AcceptTCP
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
public import Net.Proof.net.EmbeddedConn__Close
public import Perennial.Proof.time.Link
public import Perennial.Proof.math.rand.Link
public import Perennial.Proof.sync.atomic.Link
public import Net.Proof.net.Conn__Read
public import Net.Proof.net.EmbeddedConn__Read
public import Net.Proof.net.Conn__Write
public import Perennial.Proof.github_com.tchajed.marshal.Link
public import Perennial.Proof.crypto.sha1.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.bytes.Link
public import Perennial.Proof.sync.Link
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__reapOnce
public import Chord.Proof.github_com.armon.go_chord.putBool
public import Chord.Proof.github_com.armon.go_chord.putError
public import Chord.Proof.github_com.armon.go_chord.putVnodes
public import Chord.Proof.github_com.armon.go_chord.trimSlice
public import Chord.Proof.github_com.armon.go_chord.notFound
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__get
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__lookup
public import Chord.Proof.github_com.armon.go_chord.InitLocalTransport
public import Chord.Proof.github_com.armon.go_chord.localVnode__init
public import Chord.Proof.github_com.armon.go_chord.localVnode__genId
public import Chord.Proof.github_com.armon.go_chord.LocalTransport__Register
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__Register
public import Chord.Proof.github_com.armon.go_chord.Vnode__String
public import Chord.Proof.github_com.armon.go_chord.Ring__Len
public import Chord.Proof.github_com.armon.go_chord.Ring__Less
public import Chord.Proof.github_com.armon.go_chord.Ring__Swap
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__Ping
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__GetPredecessor
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__Notify
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__callNone
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__ClearPredecessor
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__SkipSuccessor
public import Chord.Proof.github_com.armon.go_chord.LocalTransport__get
public import Chord.Proof.github_com.armon.go_chord.LocalTransport__Ping
public import Chord.Proof.github_com.armon.go_chord.LocalTransport__GetPredecessor
public import Chord.Proof.github_com.armon.go_chord.LocalTransport__ClearPredecessor
public import Chord.Proof.github_com.armon.go_chord.Ring__invokeDelegate
public import Chord.Proof.github_com.armon.go_chord.localVnode__GetPredecessor
public import Chord.Proof.github_com.armon.go_chord.localVnode__ClearPredecessor
public import Perennial.Proof.sort.Link
public import Chord.Proof.encoding.binary.bigEndian__PutUint16
public import Chord.Proof.encoding.binary.intDataSize
public import Chord.Proof.encoding.binary.encodeFast
public import Chord.Proof.encoding.binary.Write
public import Chord.Proof.github_com.armon.go_chord.LocalTransport__FindSuccessors
public import Chord.Proof.github_com.armon.go_chord.localVnode__knownSuccessors
public import Chord.Proof.github_com.armon.go_chord.between
public import Chord.Proof.github_com.armon.go_chord.betweenRightIncl
public import Chord.Proof.github_com.armon.go_chord.closestPreceedingVnodeIterator__init
public import Chord.Proof.github_com.armon.go_chord.closestPreceedingVnodeIterator__Next
public import Chord.Proof.github_com.armon.go_chord.closest_preceeding_vnode
public import Chord.Proof.github_com.armon.go_chord.distance
public import Chord.Proof.github_com.armon.go_chord.distanceWidth
public import Chord.Proof.github_com.armon.go_chord.maskBits
public import Chord.Proof.github_com.armon.go_chord.trimLeadingZeros
public import Chord.Proof.github_com.armon.go_chord.powerOffset
public import Chord.Proof.github_com.armon.go_chord.localVnode__firstSuccessor
public import Chord.Proof.github_com.armon.go_chord.localVnode__dropFirstSuccessor
public import Chord.Proof.github_com.armon.go_chord.localVnode__insertSuccessor
public import Chord.Proof.github_com.armon.go_chord.localVnode__removeSuccessor
public import Chord.Proof.github_com.armon.go_chord.localVnode__Notify
public import Chord.Proof.github_com.armon.go_chord.localVnode__SkipSuccessor
public import Chord.Proof.github_com.armon.go_chord.LocalTransport__Notify
public import Chord.Proof.github_com.armon.go_chord.LocalTransport__SkipSuccessor
public import Chord.Proof.github_com.armon.go_chord.TCPTransport__handleConn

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
    sync.atomic.wp_LoadInt32 net.conn.Read.wp_proofLc net.conn.Close.wp_proof net.DialTimeout.wp_proof
    wp_TCPTransport_setupConn
/-- Over the clock extension (`time.Now`): not yet in the chain to the cross-package results, whose
link (`chordnet/Link.lean`'s section) has no clock instances (H3, `notes/hub-requests.md`). -/
theorem wp_TCPTransport_returnConn :
    TCPTransport.returnConn.spec (GF := GF) (hG := hG) :=
  TCPTransport.returnConn.wp_proof time.wp_Now sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
    sync.atomic.wp_LoadInt32 net.conn.Close.wp_proof
/-- `call`, linked over the clock extension (`time.After`, and `getConn`/`returnConn`'s `time.Now`). -/
theorem wp_TCPTransport_call_clock :
    TCPTransport.call.spec (GF := GF) (hG := hG) :=
  TCPTransport.call.wp_proof time.wp_After fmt.wp_Errorf net.conn.Close.wp_proof
    wp_TCPTransport_getConn wp_TCPTransport_returnConn wp_writeFrame wp_readFrame
/-- H3 applied: the link sections have the clock instances. -/
theorem wp_TCPTransport_call : TCPTransport.call.spec (GF := GF) (hG := hG) :=
  wp_TCPTransport_call_clock
theorem wp_TCPTransport_callVnodes : TCPTransport.callVnodes.spec (GF := GF) (hG := hG) :=
  TCPTransport.callVnodes.wp_proof wp_TCPTransport_call wp_newDecoder wp_decoder_getVnodes
    wp_decoder_getError wp_decoder_done

-- go-chord's internal functions
theorem wp_Vnode_String [HasExt reflectExt] : Vnode.String.spec (GF := GF) (hG := hG) :=
  Vnode.String.wp_proof fmt.wp_Sprintf
theorem wp_TCPTransport_Register [HasExt reflectExt] : TCPTransport.Register.spec (GF := GF) (hG := hG) :=
  TCPTransport.Register.wp_proof wp_Vnode_String
theorem wp_LocalTransport_Register [HasExt reflectExt] : LocalTransport.Register.spec (GF := GF) (hG := hG) :=
  LocalTransport.Register.wp_proof wp_Vnode_String wp_TCPTransport_Register
theorem wp_binary_PutUint16 : encoding.binary.bigEndian.PutUint16.spec (GF := GF) (hG := hG) :=
  encoding.binary.bigEndian.PutUint16.wp_proof
theorem wp_binary_intDataSize : encoding.binary.intDataSize.spec (GF := GF) (hG := hG) :=
  encoding.binary.intDataSize.wp_proof
theorem wp_binary_encodeFast : encoding.binary.encodeFast.spec (GF := GF) (hG := hG) :=
  encoding.binary.encodeFast.wp_proof wp_binary_PutUint16
theorem wp_binary_Write : encoding.binary.Write.spec (GF := GF) (hG := hG) :=
  encoding.binary.Write.wp_proof wp_binary_intDataSize wp_binary_encodeFast crypto.sha1.digest.wp_Write
theorem wp_localVnode_genId : localVnode.genId.spec (GF := GF) (hG := hG) :=
  localVnode.genId.wp_proof wp_sha1_New crypto.sha1.digest.wp_Write wp_binary_Write wp_sha1_digest_Sum
theorem wp_localVnode_init [HasExt reflectExt] : localVnode.init.spec (GF := GF) (hG := hG) :=
  localVnode.init.wp_proof wp_localVnode_genId wp_LocalTransport_Register
theorem wp_InitLocalTransport : InitLocalTransport.spec (GF := GF) (hG := hG) :=
  InitLocalTransport.wp_proof
theorem wp_Ring_Len : Ring.Len.spec (GF := GF) (hG := hG) := Ring.Len.wp_proof
theorem wp_Ring_Less : Ring.Less.spec (GF := GF) (hG := hG) := Ring.Less.wp_proof bytes.wp_Compare
theorem wp_Ring_Swap : Ring.Swap.spec (GF := GF) (hG := hG) := Ring.Swap.wp_proof
theorem wp_Ring_init [HasExt reflectExt] : Ring.init.spec (GF := GF) (hG := hG) :=
  Ring.init.wp_proof wp_InitLocalTransport wp_localVnode_init wp_Ring_Len wp_Ring_Less wp_Ring_Swap
    sort.wp_Sort
-- the vnode RPCs: the TCP client side, the local side, and LocalTransport's dispatch
theorem wp_TCPTransport_Ping : TCPTransport.Ping.spec (GF := GF) (hG := hG) :=
  TCPTransport.Ping.wp_proof wp_TCPTransport_call wp_putInt wp_putVnode wp_newDecoder
    wp_decoder_getBool wp_decoder_getError wp_decoder_done
theorem wp_TCPTransport_GetPredecessor : TCPTransport.GetPredecessor.spec (GF := GF) (hG := hG) :=
  TCPTransport.GetPredecessor.wp_proof wp_TCPTransport_call wp_putInt wp_putVnode wp_newDecoder
    wp_decoder_getVnode wp_decoder_getError wp_decoder_done
theorem wp_TCPTransport_callNone : TCPTransport.callNone.spec (GF := GF) (hG := hG) :=
  TCPTransport.callNone.wp_proof wp_TCPTransport_call wp_newDecoder wp_decoder_getError wp_decoder_done
theorem wp_TCPTransport_Notify : TCPTransport.Notify.spec (GF := GF) (hG := hG) :=
  TCPTransport.Notify.wp_proof wp_TCPTransport_callVnodes wp_putInt wp_putVnode
theorem wp_TCPTransport_ClearPredecessor : TCPTransport.ClearPredecessor.spec (GF := GF) (hG := hG) :=
  TCPTransport.ClearPredecessor.wp_proof wp_TCPTransport_callNone wp_putInt wp_putVnode
theorem wp_TCPTransport_SkipSuccessor : TCPTransport.SkipSuccessor.spec (GF := GF) (hG := hG) :=
  TCPTransport.SkipSuccessor.wp_proof wp_TCPTransport_callNone wp_putInt wp_putVnode
theorem wp_Ring_invokeDelegate : Ring.invokeDelegate.spec (GF := GF) (hG := hG) :=
  Ring.invokeDelegate.wp_proof
theorem wp_localVnode_GetPredecessor : localVnode.GetPredecessor.spec (GF := GF) (hG := hG) :=
  localVnode.GetPredecessor.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
theorem wp_localVnode_ClearPredecessor [HasExt reflectExt] : localVnode.ClearPredecessor.spec (GF := GF) (hG := hG) :=
  localVnode.ClearPredecessor.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock wp_Vnode_String
    wp_Ring_invokeDelegate
theorem wp_LocalTransport_get [HasExt reflectExt] : LocalTransport.get.spec (GF := GF) (hG := hG) :=
  LocalTransport.get.wp_proof wp_Vnode_String sync.rwmutex.RWMutex.wp_RLock sync.rwmutex.RWMutex.wp_RUnlock
theorem wp_LocalTransport_Ping [HasExt reflectExt] : LocalTransport.Ping.spec (GF := GF) (hG := hG) :=
  LocalTransport.Ping.wp_proof wp_LocalTransport_get wp_TCPTransport_Ping
theorem wp_LocalTransport_GetPredecessor [HasExt reflectExt] : LocalTransport.GetPredecessor.spec (GF := GF) (hG := hG) :=
  LocalTransport.GetPredecessor.wp_proof wp_LocalTransport_get wp_localVnode_GetPredecessor
    wp_TCPTransport_GetPredecessor
theorem wp_LocalTransport_ClearPredecessor [HasExt reflectExt] : LocalTransport.ClearPredecessor.spec (GF := GF) (hG := hG) :=
  LocalTransport.ClearPredecessor.wp_proof wp_LocalTransport_get wp_localVnode_ClearPredecessor
    wp_TCPTransport_ClearPredecessor
-- the server side's helpers
theorem wp_putBool : putBool.spec (GF := GF) (hG := hG) := putBool.wp_proof wp_putInt
theorem wp_putError : putError.spec (GF := GF) (hG := hG) := putError.wp_proof wp_putInt wp_putString
theorem wp_putVnodes : putVnodes.spec (GF := GF) (hG := hG) := putVnodes.wp_proof wp_putInt wp_putVnode
theorem wp_trimSlice : trimSlice.spec (GF := GF) (hG := hG) := trimSlice.wp_proof
theorem wp_notFound [HasExt reflectExt] : notFound.spec (GF := GF) (hG := hG) := notFound.wp_proof fmt.wp_Errorf wp_Vnode_String
theorem wp_TCPTransport_get [HasExt reflectExt] : TCPTransport.get.spec (GF := GF) (hG := hG) :=
  TCPTransport.get.wp_proof wp_Vnode_String sync.rwmutex.RWMutex.wp_RLock sync.rwmutex.RWMutex.wp_RUnlock
theorem wp_TCPTransport_lookup [HasExt reflectExt] : TCPTransport.lookup.spec (GF := GF) (hG := hG) :=
  TCPTransport.lookup.wp_proof wp_TCPTransport_get
theorem wp_min : min.spec (GF := GF) (hG := hG) := min.wp_proof
theorem wp_time_AfterFuncTok : time.AfterFunc.specTok (GF := GF) (hG := hG) :=
  time.AfterFunc.wp_proofTok time.wp_when time.wp_newTimer
theorem wp_log_PrintfOk : log.PrintfOk.spec (GF := GF) (hG := hG) := log.PrintfOk.wp_proof
theorem wp_randStabilize : randStabilize.spec (GF := GF) (hG := hG) :=
  randStabilize.wp_proof math.rand.wp_Int63n
theorem wp_Ring_shutdownCh : Ring.shutdownCh.spec (GF := GF) (hG := hG) :=
  Ring.shutdownCh.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
theorem wp_mergeErrors : mergeErrors.spec (GF := GF) (hG := hG) := mergeErrors.wp_proof fmt.wp_Errorf
theorem wp_localVnode_knownSuccessors : localVnode.knownSuccessors.spec (GF := GF) (hG := hG) :=
  localVnode.knownSuccessors.wp_proof
theorem wp_between : between.spec (GF := GF) (hG := hG) := between.wp_proof bytes.wp_Compare
theorem wp_localVnode_insertSuccessor : localVnode.insertSuccessor.spec (GF := GF) (hG := hG) :=
  localVnode.insertSuccessor.wp_proof bytes.wp_Equal wp_between
theorem wp_localVnode_removeSuccessor : localVnode.removeSuccessor.spec (GF := GF) (hG := hG) :=
  localVnode.removeSuccessor.wp_proof bytes.wp_Equal
theorem wp_Ring_setLocalSuccessors : Ring.setLocalSuccessors.spec (GF := GF) (hG := hG) :=
  Ring.setLocalSuccessors.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock wp_min
    wp_localVnode_insertSuccessor
theorem wp_betweenRightIncl : betweenRightIncl.spec (GF := GF) (hG := hG) :=
  betweenRightIncl.wp_proof bytes.wp_Compare
theorem wp_localVnode_Notify : localVnode.Notify.spec (GF := GF) (hG := hG) :=
  localVnode.Notify.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock wp_between wp_Ring_invokeDelegate
theorem wp_localVnode_SkipSuccessor [HasExt reflectExt] : localVnode.SkipSuccessor.spec (GF := GF) (hG := hG) :=
  localVnode.SkipSuccessor.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock wp_Vnode_String
    wp_Ring_invokeDelegate wp_localVnode_knownSuccessors
theorem wp_LocalTransport_Notify [HasExt reflectExt] : LocalTransport.Notify.spec (GF := GF) (hG := hG) :=
  LocalTransport.Notify.wp_proof wp_LocalTransport_get wp_localVnode_Notify wp_TCPTransport_Notify
theorem wp_LocalTransport_SkipSuccessor [HasExt reflectExt] : LocalTransport.SkipSuccessor.spec (GF := GF) (hG := hG) :=
  LocalTransport.SkipSuccessor.wp_proof wp_LocalTransport_get wp_localVnode_SkipSuccessor
    wp_TCPTransport_SkipSuccessor
theorem wp_localVnode_firstSuccessor : localVnode.firstSuccessor.spec (GF := GF) (hG := hG) :=
  localVnode.firstSuccessor.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
theorem wp_localVnode_dropFirstSuccessor : localVnode.dropFirstSuccessor.spec (GF := GF) (hG := hG) :=
  localVnode.dropFirstSuccessor.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
theorem wp_localVnode_checkNewSuccessor [HasExt reflectExt] : localVnode.checkNewSuccessor.spec (GF := GF) (hG := hG) :=
  localVnode.checkNewSuccessor.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock fmt.wp_Errorf
    wp_between wp_localVnode_firstSuccessor wp_localVnode_dropFirstSuccessor
    wp_localVnode_knownSuccessors wp_LocalTransport_GetPredecessor wp_LocalTransport_Ping
    wp_localVnode_insertSuccessor
theorem wp_localVnode_notifySuccessor [HasExt reflectExt] : localVnode.notifySuccessor.spec (GF := GF) (hG := hG) :=
  localVnode.notifySuccessor.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock fmt.wp_Errorf
    wp_localVnode_firstSuccessor wp_LocalTransport_Notify wp_LocalTransport_Ping wp_between
    bytes.wp_Equal wp_localVnode_insertSuccessor wp_localVnode_removeSuccessor
theorem wp_TCPTransport_FindSuccessors : TCPTransport.FindSuccessors.spec (GF := GF) (hG := hG) :=
  TCPTransport.FindSuccessors.wp_proof wp_TCPTransport_callVnodes wp_putInt wp_putVnode wp_putBytes
-- the finger table's helpers
theorem wp_maskBits : maskBits.spec (GF := GF) (hG := hG) := maskBits.wp_proof
theorem wp_trimLeadingZeros : trimLeadingZeros.spec (GF := GF) (hG := hG) := trimLeadingZeros.wp_proof
theorem wp_powerOffset : powerOffset.spec (GF := GF) (hG := hG) :=
  powerOffset.wp_proof wp_maskBits wp_trimLeadingZeros
theorem wp_distanceWidth : distanceWidth.spec (GF := GF) (hG := hG) := distanceWidth.wp_proof
theorem wp_distance : distance.spec (GF := GF) (hG := hG) := distance.wp_proof wp_maskBits
theorem wp_closest_preceeding_vnode : closest_preceeding_vnode.spec (GF := GF) (hG := hG) :=
  closest_preceeding_vnode.wp_proof wp_distanceWidth wp_distance bytes.wp_Compare
theorem wp_cp_init : closestPreceedingVnodeIterator.init.spec (GF := GF) (hG := hG) :=
  closestPreceedingVnodeIterator.init.wp_proof
theorem wp_cp_Next [HasExt reflectExt] : closestPreceedingVnodeIterator.Next.spec (GF := GF) (hG := hG) :=
  closestPreceedingVnodeIterator.Next.wp_proof wp_between wp_closest_preceeding_vnode wp_Vnode_String
theorem wp_LocalTransport_FindSuccessorsL [HasExt reflectExt] : LocalTransport.FindSuccessors.specL (GF := GF) (hG := hG) :=
  LocalTransport.FindSuccessors.wp_proofL wp_LocalTransport_get wp_TCPTransport_FindSuccessors
theorem wp_localVnode_FindSuccessorsS [HasExt reflectExt] : localVnode.FindSuccessors.specS (GF := GF) (hG := hG) :=
  localVnode.FindSuccessors.wp_proofS sync.Mutex.wp_Lock sync.Mutex.wp_Unlock fmt.wp_Errorf
    wp_log_PrintfOk wp_localVnode_knownSuccessors wp_betweenRightIncl wp_cp_init wp_cp_Next
    wp_Vnode_String wp_LocalTransport_FindSuccessorsL
theorem wp_localVnode_FindSuccessors [HasExt reflectExt] : localVnode.FindSuccessors.spec (GF := GF) (hG := hG) :=
  localVnode.FindSuccessors.wp_proof wp_localVnode_FindSuccessorsS
theorem wp_localVnode_fixFingerTable [HasExt reflectExt] : localVnode.fixFingerTable.spec (GF := GF) (hG := hG) :=
  localVnode.fixFingerTable.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock wp_powerOffset
    wp_betweenRightIncl wp_localVnode_FindSuccessorsS
theorem wp_localVnode_checkPredecessor [HasExt reflectExt] : localVnode.checkPredecessor.spec (GF := GF) (hG := hG) :=
  localVnode.checkPredecessor.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock wp_LocalTransport_Ping
/-- `stabilize` from `schedule`, a later away (the half of the Löb induction `schedule`'s proof uses). -/
theorem wp_localVnode_stabilizeL [HasExt reflectExt] : localVnode.stabilize.specL (GF := GF) (hG := hG) :=
  localVnode.stabilize.wp_proofL sync.Mutex.wp_Lock sync.Mutex.wp_Unlock time.wp_Now wp_log_PrintfOk
    wp_Ring_shutdownCh wp_localVnode_checkNewSuccessor wp_localVnode_notifySuccessor
    wp_localVnode_fixFingerTable wp_localVnode_checkPredecessor
theorem wp_localVnode_schedule [HasExt reflectExt] : localVnode.schedule.spec (GF := GF) (hG := hG) :=
  localVnode.schedule.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock wp_randStabilize
    wp_time_AfterFuncTok wp_localVnode_stabilizeL
theorem wp_Ring_schedule [HasExt reflectExt] : Ring.schedule.spec (GF := GF) (hG := hG) :=
  Ring.schedule.wp_proof wp_localVnode_schedule
theorem wp_Ring_nearestVnode : Ring.nearestVnode.spec (GF := GF) (hG := hG) := Ring.nearestVnode.wp_proof
  bytes.wp_Compare
theorem wp_Ring_stopVnodes : Ring.stopVnodes.spec (GF := GF) (hG := hG) := Ring.stopVnodes.wp_proof
  sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
theorem wp_Ring_stopDelegate [HasExt reflectExt] : Ring.stopDelegate.spec (GF := GF) (hG := hG) := Ring.stopDelegate.wp_proof
/-- `stabilize`'s spec, from `wp_localVnode_stabilizeL` and `schedule`'s (Löb induction, closed). -/
theorem wp_localVnode_stabilize [HasExt reflectExt] : localVnode.stabilize.spec (GF := GF) (hG := hG) := by
  intro ok lv
  iintro %Φ Hpre HΦ
  ihave #H := wp_localVnode_stabilizeL ok lv $$ []
  · inext
    iapply (localVnode.schedule.wp_proofI sync.Mutex.wp_Lock sync.Mutex.wp_Unlock wp_randStabilize
      wp_time_AfterFuncTok wp_localVnode_stabilizeL ok)
  iapply H $$ Hpre HΦ
theorem wp_localVnode_leave [HasExt reflectExt] : localVnode.leave.spec (GF := GF) (hG := hG) :=
  localVnode.leave.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock wp_Ring_invokeDelegate
    wp_mergeErrors wp_LocalTransport_SkipSuccessor wp_LocalTransport_ClearPredecessor
theorem wp_TCPTransport_ListVnodes : TCPTransport.ListVnodes.spec (GF := GF) (hG := hG) :=
  TCPTransport.ListVnodes.wp_proof wp_TCPTransport_callVnodes wp_putInt wp_putString
theorem wp_nearestVnodeToKey : nearestVnodeToKey.spec (GF := GF) (hG := hG) := nearestVnodeToKey.wp_proof
  bytes.wp_Compare

theorem wp_DefaultConfig : DefaultConfig.spec (GF := GF) (hG := hG) := DefaultConfig.wp_proof
/-- The server side: `handleConn`, which `listen` starts for each accepted connection. -/
theorem wp_TCPTransport_handleConn [HasExt reflectExt] : TCPTransport.handleConn.spec (GF := GF) (hG := hG) :=
  TCPTransport.handleConn.wp_proof sync.atomic.wp_LoadInt32 sync.rwmutex.RWMutex.wp_Lock
    sync.rwmutex.RWMutex.wp_Unlock sync.rwmutex.RWMutex.wp_RLock sync.rwmutex.RWMutex.wp_RUnlock
    net.conn.Close.wp_proof wp_log_PrintfOk wp_readFrame wp_writeFrame wp_newDecoder wp_decoder_getInt
    wp_decoder_getVnode wp_decoder_getString wp_decoder_getBytes wp_decoder_done wp_putBool wp_putVnode
    wp_putVnodes wp_putError wp_trimSlice wp_notFound wp_TCPTransport_lookup wp_localVnode_GetPredecessor
    wp_localVnode_Notify wp_localVnode_FindSuccessors wp_localVnode_ClearPredecessor
    wp_localVnode_SkipSuccessor
theorem wp_TCPTransport_listen [HasExt reflectExt] : TCPTransport.listen.spec (GF := GF) (hG := hG) :=
  TCPTransport.listen.wp_proof net.TCPListener.AcceptTCP.wp_proof sync.atomic.wp_LoadInt32
    fmt.wp_Printf wp_TCPTransport_setupConn wp_TCPTransport_handleConn
theorem wp_TCPTransport_reapOnce : TCPTransport.reapOnce.spec (GF := GF) (hG := hG) :=
  TCPTransport.reapOnce.wp_proof time.wp_Since sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
    net.conn.Close.wp_proof
theorem wp_TCPTransport_reapOld : TCPTransport.reapOld.spec (GF := GF) (hG := hG) :=
  TCPTransport.reapOld.wp_proof sync.atomic.wp_LoadInt32 time.wp_Sleep wp_TCPTransport_reapOnce
theorem wp_InitTCPTransport [HasExt reflectExt] : InitTCPTransport.spec (GF := GF) (hG := hG) :=
  InitTCPTransport.wp_proof net.Listen.wp_proof wp_TCPTransport_listen wp_TCPTransport_reapOld
theorem wp_Create [HasExt reflectExt] : Create.spec (GF := GF) (hG := hG) :=
  Create.wp_proof wp_sha1_New wp_sha1_digest_Size wp_Ring_init wp_Ring_setLocalSuccessors
    wp_Ring_schedule
theorem wp_Join [HasExt reflectExt] : Join.spec (GF := GF) (hG := hG) :=
  Join.wp_proof fmt.wp_Errorf wp_sha1_New wp_sha1_digest_Size wp_TCPTransport_ListVnodes
    wp_TCPTransport_FindSuccessors wp_nearestVnodeToKey wp_Ring_init wp_localVnode_stabilize
    sync.Mutex.wp_Lock sync.Mutex.wp_Unlock wp_localVnode_insertSuccessor
theorem wp_Ring_Lookup [HasExt reflectExt] : Ring.Lookup.spec (GF := GF) (hG := hG) :=
  Ring.Lookup.wp_proof fmt.wp_Errorf wp_sha1_New crypto.sha1.digest.wp_Write wp_sha1_digest_Sum
    wp_Ring_nearestVnode wp_localVnode_FindSuccessors
theorem wp_Ring_Leave [HasExt reflectExt] : Ring.Leave.spec (GF := GF) (hG := hG) :=
  Ring.Leave.wp_proof wp_Ring_stopVnodes wp_Ring_stopDelegate wp_localVnode_leave wp_mergeErrors

end link

end EtcdGrove.chord

end Perennial
