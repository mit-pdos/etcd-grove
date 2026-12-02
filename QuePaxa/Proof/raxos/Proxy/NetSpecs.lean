/-
Package `proxy`: the internal specs of `Proxy.NetworkInit`'s routines (`proxynetwork.go`), proved
in `Net*.lean`, and the unpacking of `proxyShared` they share.
-/
module

public import QuePaxa.Proof.raxos.Replica
public import QuePaxa.Proof.raxos.Proxy.MsgBuf
public import QuePaxa.Proof.raxos.Cons.Laws
public import QuePaxa.Proof.raxos.IoReadFullSpec
public import QuePaxa.Proof.raxos.LibDeps
public import Net.Proof.net.ConnIo
public import Net.Spec.net.Listen
public import Net.Spec.net.Listener__Accept
public import Net.Spec.net.Dial
public import Net.Spec.net.Conn__Write
public import Net.Spec.net.Conn__Close
public import Net.Spec.net.Conn__Read
public import Spec.bufio.NewReaderOk
public import Spec.bufio.NewWriter
public import Spec.bufio.Reader__ReadByte
public import Spec.bufio.Reader__ReadOk
public import Proof.bufio.ReaderLaws
public import Spec.bufio.Writer__Write
public import Spec.bufio.Writer__WriteByte
public import Spec.bufio.Writer__Flush
public import Perennial.Proof.io.Link
public import Perennial.Proof.time

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open Perennial.raxos.pure Perennial.raxos.msg
open raxos.replica.src
open EtcdGrove (bufio.ownBufReader bufio.ownBufWriter)

section names
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]

/-- Client `cl`'s peer name, as `connectToClient`'s map keys see it. -/
theorem peer_w64 (cl : Nat) (hcl : cl < nC) : W64 (sint.Z (W32 (21 + cl))) = W64 (21 + cl) := by
  have := nC_lt
  have h : sint.Z (W32 (21 + (cl : Int))) = 21 + (cl : Int) := by word
  push_cast; rw [h]

/-- Client `cl`'s handshake: its name's two low bytes, then two zeros. -/
theorem hs_client (cl : Nat) :
    hs (21 + cl) = [W8 (((21 + cl) % 256 : Nat) : Int), W8 (((21 + cl) / 256 % 256 : Nat) : Int),
      W8 0, W8 0] := rfl

/-- The accept routine's decoding of a handshake of a name below `2 ^ 16`. -/
theorem hs_decode16 (n : Nat) (hn : n < 65536) :
    W32 (uint.Z (W16 (uint.Z (W8 ((n % 256 : Nat) : Int))) |||
      W16 (uint.Z (W8 ((n / 256 % 256 : Nat) : Int))) <<< W64 8)) = W32 (n : Int) := by
  have e1 : W16 (uint.Z (W8 ((n % 256 : Nat) : Int))) = BitVec.ofNat 16 (n % 256) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; word
  have e2 : W16 (uint.Z (W8 ((n / 256 % 256 : Nat) : Int))) = BitVec.ofNat 16 (n / 256 % 256) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; word
  have key : ∀ x : BitVec 16, BitVec.setWidth 16 (BitVec.setWidth 8 x) |||
      BitVec.setWidth 16 (BitVec.setWidth 8 (x >>> 8)) <<< (8#64) = x := by
    -- bit by bit (no `bv_decide`: its native-code axiom would enter the trust base)
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.shiftLeft_eq']
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight]
    by_cases h8 : i < 8
    · simp [h8, hi]
    · simp [h8, hi, show 8 + (i - 8) = i by omega, show i - 8 < 8 by omega]
      intro _; omega
  have e3 : BitVec.ofNat 16 (n % 256) ||| BitVec.ofNat 16 (n / 256 % 256) <<< W64 8 =
      BitVec.ofNat 16 n := by
    have k := key (BitVec.ofNat 16 n)
    have a1 : BitVec.setWidth 16 (BitVec.setWidth 8 (BitVec.ofNat 16 n)) = BitVec.ofNat 16 (n % 256) := by
      apply BitVec.eq_of_toNat_eq; simp
    have a2 : BitVec.setWidth 16 (BitVec.setWidth 8 (BitVec.ofNat 16 n >>> 8)) =
        BitVec.ofNat 16 (n / 256 % 256) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    rw [a1, a2] at k
    exact k
  rw [e1, e2, e3]
  apply BitVec.eq_of_toNat_eq; word

/-- The accept routine's decoding of client `cl`'s handshake. -/
theorem hs_decode (cl : Nat) (hcl : cl < nC) :
    W32 (uint.Z (W16 (uint.Z (W8 (((21 + cl) % 256 : Nat) : Int))) |||
      W16 (uint.Z (W8 (((21 + cl) / 256 % 256 : Nat) : Int))) <<< W64 8)) = W32 (21 + cl) := by
  have := nC_lt
  rw [hs_decode16 (21 + cl) (by omega)]; push_cast; rfl

end names

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]
variable [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions]

/-- `pr.internalSendMessage(peer, rp)` for an answer `rp` (as `outP` gives it: client `cl`'s
request `x`'s result `r`, frozen, well formed and short: it marshals, item 7). -/
abbrev internalSendMessage.spec : Prop :=
  ∀ (γ : QNames) (c : QConf) (k : Nat) (pr : Loc) (peer : w64) (rp : raxos.common.RPCPair) (l : Loc)
    (cl : Nat) (x r : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ proxyShared γ c k pr ∗
      ⌜rp.Code' = W8 1 ∧
        rp.Obj' = interface.mkOk (go.GoType.PointerType raxos.proto.client.ClientBatch.ty) #l⌝ ∗
      ⌜batchOk ⟨x, clientName cl, [r]⟩ ∧ (encBatch ⟨x, clientName cl, [r]⟩).length < 2 ^ 48⌝ ∗
      cbRoC l (cbOfBatch ⟨x, clientName cl, [r]⟩) ∗ opAns γ x r }}
    (App (App (Val (pr @!! go.GoType.PointerType Proxy.ty @!! go!"internalSendMessage"))
      (Val #peer)) (Val #rp))
  {{ RET #(); True }}

/-- `pr.startOutgoingLinks()`: the 200 senders. -/
abbrev startOutgoingLinks.spec : Prop :=
  ∀ (γ : QNames) (c : QConf) (k : Nat) (pr : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ proxyShared γ c k pr }}
    (App (Val (pr @!! go.GoType.PointerType Proxy.ty @!! go!"startOutgoingLinks")) (Val #()))
  {{ RET #(); True }}

/-- `pr.connectionListener(br, 21 + cl)`: the reader of a connection `cn` accepted on the
proxy's port (a `*bufio.Reader` over its acceptor's end, whose every non-empty read is allowed),
after client `cl`'s handshake, no frame read yet. -/
abbrev connectionListener.spec : Prop :=
  ∀ (γ : QNames) (c : QConf) (k : Nat) (pr br : Loc) (ri : GoInterfaceOk)
    (Pre : List w8 → Nat → Prop) (E : List w8 → GoInterface → IProp GF) (cn : Nat) (cl : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ proxyShared γ c k pr ∗
      ⌜∀ r m, 0 < m → Pre r m⌝ ∗
      bufio.ownBufReader br ri Pre (recvTokL cn true (proxyInProto γ k)) E (hs (21 + cl)) ∗
      rdCtr γ cn 0 }}
    (App (App (Val (pr @!! go.GoType.PointerType Proxy.ty @!! go!"connectionListener"))
      (Val #br)) (Val #(W32 (21 + cl))))
  {{ RET #(); True }}

/-- `pr.connectToClient(21 + cl)`: dial client `cl` back, publish the writer. -/
abbrev connectToClient.spec : Prop :=
  ∀ (γ : QNames) (c : QConf) (k : Nat) (pr : Loc) (cl : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ proxyShared γ c k pr ∗ ⌜cl < nC⌝ }}
    (App (Val (pr @!! go.GoType.PointerType Proxy.ty @!! go!"connectToClient"))
      (Val #(W32 (21 + cl))))
  {{ RET #(); True }}

/-- `pr.waitForConnections()`: the accept routine (its right to run once: `netTok γ k`). -/
abbrev waitForConnections.spec : Prop :=
  ∀ (γ : QNames) (c : QConf) (k : Nat) (pr : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗ proxyShared γ c k pr ∗ netTok γ k }}
    (App (Val (pr @!! go.GoType.PointerType Proxy.ty @!! go!"waitForConnections")) (Val #()))
  {{ RET #(); True }}

end specs

section unpack
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]
variable [raxos.replica.src.Assumptions]

/-- What the network routines use of `proxyShared`. -/
theorem proxyShared_net (γ : QNames) (c : QConf) (k : Nat) (pr : Loc) :
    proxyShared (GF := GF) γ c k pr ⊢
      sharedFacts γ c k ∗ sharedConsts c k pr ∗ sharedChans γ k pr ∗ sharedLoop γ k pr ∗
      sharedNet γ k pr := by
  unfold proxyShared proxySharedDef
  iintro ⟨%_hs, %γs, %cb, %bm, %ebm, #Hf, #Hc, -, #Hch, #Hl, #Hn⟩
  iframe Hf Hc Hch Hl Hn

end unpack

end Perennial.raxos
