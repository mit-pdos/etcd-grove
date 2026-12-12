/- Lean-first (no Rocq counterpart).

The proof of `InitTCPTransport.spec` (`Chord/Spec/github_com/armon/go_chord/InitTCPTransport.lean`): not written yet (phase 3,
`notes/chord-plain-plan.md` §6). Its callees' specs become hypotheses of `wp_proof` as it is written.
-/
module

public import Chord.Spec.github_com.armon.go_chord.InitTCPTransport
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__listen
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__reapOld
public import Chord.Proof.github_com.armon.go_chord.Defs
public import Net.Proof.net.AtAddr
public import Perennial.Proof.sync.RWMutexThreads
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : Net.NetProtoGS]

theorem InitTCPTransport.wp_proof
    (wp_Listen : net.Listen.spec (GF := GF) (hG := hG))
    (wp_listen : TCPTransport.listen.spec (GF := GF) (hG := hG))
    (wp_reapOld : TCPTransport.reapOld.spec (GF := GF) (hG := hG)) :
    InitTCPTransport.spec (GF := GF) (hG := hG) := by
  intro ok listen tmo
  wp_start as ⟨#Hnet, #Haddr⟩
  ihave #Hap : addrProto listen (reqProto ok) (repProto ok) $$ []
  · iunfold chordAddr at Haddr; iexact Haddr
  ihave %Haok := addrTok_ok listen $$ [Hap]
  · iapply addrProto_tok; iexact Hap
  ihave #HnetPk : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · solve_pkg_init
  wp_auto
  wp_apply (net.Listen.spec_addrOk wp_Listen) go!"tcp" net.tcpNet_tcp listen as %li %err Hres
  · isplitr
    · ipureintro; exact Haok
    iapply listen_au; iexact Hap
  icases Hres with (⟨%He, %l, #Hli, Hlis, #Hla⟩ | ⟨%x, -, #HE⟩)
  · subst He
    wp_apply (wp_map_make1 (K := GoString) (V := Loc) go.string
      (go.GoType.PointerType localRPC.ty)) as %lm Hlm
    wp_apply (wp_map_make1 (K := Loc) (V := Unit) (go.GoType.PointerType net.TCPConn.ty)
      (go.GoType.StructType [])) as %im Him
    wp_apply (wp_map_make1 (K := GoString) (V := GoSlice) go.string
      (go.GoType.SliceType (go.GoType.PointerType tcpOutConn.ty))) as %pm Hpm
    iunfold net.isListener at Hli
    icases Hli with ⟨%sk, %x, %Hli, #Hlat⟩
    subst Hli
    wp_auto
    iStructNamed «$r0»
    ipersist sock
    ipersist timeout
    ipersist maxIdle
    ipersist local'
    ipersist inbound
    imod sync.init_Mutex (poolInv ok «$r0_ptr») ⊤ _ $$ poolLock [pool Hpm] with #Hpl
    · inext
      iunfold poolInv
      iexists pm, ∅
      iframe pool Hpm
      iapply BigSepM.bigSepM_empty.2; itrivial
    imod sync.init_RWMutex (tcpLockP ok lm im) (E := ⊤) _ $$ [Hlm Him] lock with Hrds
    · inext
      iunfold tcpLockP
      iexists ∅, ∅
      iframe Hlm Him
      iapply BigSepM.bigSepM_empty.2; itrivial
    obtain ⟨n, hn⟩ : ∃ n, Int.toNat sync.rwmutex.actualMaxReaders = n + 1 :=
      ⟨Int.toNat sync.rwmutex.actualMaxReaders - 1,
        by have := sync.actualMaxReaders_ge_2; omega⟩
    rw [hn]
    simp only [List.replicate]
    icases Hrds with ⟨Hrd, -⟩
    ihave #Hguard := sync.ownRWMutex_isRWMutexGuard _ _ $$ Hrd
    imod inv_alloc tcpShutN ⊤ iprop(∃ x : w32, «$r0_ptr».[TCPTransport, go!"shutdown"] ↦ x) $$ [shutdown]
      with #Hsh
    · inext; iexists _; iexact shutdown
    ihave #Hout : isTCPOut ok «$r0_ptr» $$ []
    · iunfold isTCPOut
      iexists sk, tmo, _
      iframe sock timeout maxIdle Hsh Hpl Hnet
      iapply chordNet_small; iexact Hnet
    ihave #Hin : isTCPIn ok «$r0_ptr» $$ []
    · iunfold isTCPIn
      iexists lm, im
      iframe local' inbound Hguard
    ihave #Htcp : isTCP ok «$r0_ptr» $$ []
    · iunfold isTCP; iframe Hout Hin
    wp_apply wp_fork $$ [Hlis]
    · wp_apply wp_listen ok «$r0_ptr» sk l x listen $$ [Hlis]
      · iframe Htcp sock Hlat Hlis Hla
        iunfold chordAddr; iexact Hap
      itrivial
    wp_apply wp_fork
    · wp_apply wp_reapOld ok «$r0_ptr»
      · iframe Hout
      itrivial
    iapply HΦ
    iright
    iframe Htcp
    ipureintro; rfl
  · ihave %Hne := net.resErr_netErr _ _ _ _ _ _ _ $$ HE
    obtain ⟨pe, rfl⟩ := Hne.2 (by intro h; cases h)
    wp_auto
    iapply HΦ
    ileft; ipureintro; intro h; cases h

end proof

end github_com.armon.go_chord

end Perennial
