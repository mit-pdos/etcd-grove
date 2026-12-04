/-
The proof of `grpc.newServerTransport` (`Spec/google_golang_org/grpc/newServerTransport.lean`): the
connection's addresses (`Conn.RemoteAddr`, `Conn.LocalAddr`), the peer and the `done` channel (a
broadcast channel, open) allocated, the struct's read-only fields made persistent, the two locks
initialized with their invariants (`srvWireLk` at no frame, `srvConnLk` with no stream) and the two
ghost variables allocated, their other halves returned.
-/
module

public import Spec.google_golang_org.grpc.newServerTransport
public import Net.Spec.net.Conn__RemoteAddr
public import Net.Spec.net.Conn__LocalAddr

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

theorem grpc.newServerTransport.wp_proof
    (wp_RemoteAddr : net.Conn.RemoteAddr.spec (GF := GF) (hG := hG))
    (wp_LocalAddr : net.Conn.LocalAddr.spec (GF := GF) (hG := hG)) :
    grpc.newServerTransport.spec (GF := GF) (hG := hG) := by
  intro Svc Ps c cn a la ra mx sh W
  wp_start as ⟨#Hca, #Hcis, Hsend, Hw, #Hsh⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iapply wp_fupd
  (try wp_auto)
  wp_apply wp_RemoteAddr c cn true a la ra $$ [$Hca]
  (try wp_auto)
  wp_apply wp_LocalAddr c cn true a la ra $$ [$Hca]
  (try wp_auto)
  wp_apply chan.wp_make1 (V := Unit) as %dch %γd ⟨#Hch, %_, Hoc⟩
  imod alloc_broadcast_chan (E := ⊤) (iprop(True) : IProp GF) γd dch $$ Hch Hoc with Hbc
  (try wp_auto)
  iStructNamed «$r0»
  icases ownBroadcastChan_open _ _ _ _ $$ Hbc with ⟨%γch, #Hint, Hown⟩
  ihave #Hbcu := ownBroadcastChan_close dch γd iprop(True) .Unknown γch $$ [Hint]
  · dsimp only
    iframe Hint
  ihave Hbc := ownBroadcastChan_close dch γd iprop(True) .Pending γch $$ [Hint Hown]
  · iframe Hint Hown
  imod dghostVar_alloc (GF := GF) (0 : Nat) with ⟨%γdn, Hdn⟩
  imod dghostVar_alloc (GF := GF) Loc.null with ⟨%γsp, Hsp⟩
  icases dghostVar_split γdn (0 : Nat) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) $$ [Hdn]
    with ⟨Hdn1, Hdn2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hdn
  icases dghostVar_split γsp Loc.null (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) $$ [Hsp]
    with ⟨Hsp1, Hsp2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hsp
  imod sync.init_Mutex (srvWireLk Svc Ps cn ⟨γdn, γsp⟩) ⊤ _ $$ wmu [Hsend Hdn1 Hw] with #Hwmu
  · inext
    unfold srvWireLk
    iexists W, 0
    iframe Hsend Hdn1
    icases Hw with (%h | #Hc)
    · ileft
      iexists []
      isplitr
      · ipureintro
        obtain ⟨h1, h2⟩ := h
        refine ⟨h1, by simp [h2], by simp, ?_⟩
        intro j hj
        simp [srvFramesPos] at hj
        omega
      · iapply srvFramesOk_nil
    · iright; iexact Hc
  imod sync.init_Mutex (srvConnLk «$r0_ptr» ⟨γdn, γsp⟩ dch γd) ⊤ _ $$ mu
      [draining closed stream Hsp1 Hbc] with #Hmu
  · inext
    unfold srvConnLk
    iexists false, false, Loc.null
    iframe
    ileft; ipureintro; rfl
  ipersist conn
  ipersist peer
  ipersist maxRecv
  ipersist stats
  ipersist done
  imodintro
  iapply HΦ
  iexists «$v1_ptr», ⟨γdn, γsp⟩
  iframe «$v1» Hdn2 Hsp2
  unfold srvTransIs
  iexists dch, γd
  iframe #

end proof

end EtcdGrove
end Perennial
