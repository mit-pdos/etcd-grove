/-
The proof of `Spec/google_golang_org/grpc/peer/Peer__String.lean` over grpc's translated body
(`peer/peer.go:46`; until 2026-12-02 a trust-boundary axiom, #81 D7):

```go
func (p *Peer) String() string {
	if p == nil {
		return "Peer<nil>"
	}
	sb := &strings.Builder{}
	sb.WriteString("Peer{")
	if p.Addr != nil {
		fmt.Fprintf(sb, "Addr: '%s', ", p.Addr.String())
	} else {
		fmt.Fprintf(sb, "Addr: <nil>, ")
	}
	... (the same of LocalAddr, and of AuthInfo with AuthType())
	sb.WriteString("}")
	return sb.String()
}
```

`grpcPeerBuf p` gives `isPkgInit fmt` and a peer that is the zero one or one grpc wrote
(`grpcWrotePeer`): each address `nil` or a `*net.TCPAddr`, whose `String()` is the net model's (an
arbitrary string, over the net extension), and the auth info `nil` or `insecure`'s (`AuthType()` is
`"insecure"`). The builder is the writer of every `Fprintf` (`strings.Builder`'s `Write`).
-/
module

public import Spec.google_golang_org.grpc.peer.Peer__String
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.strings.BuilderBasics
public import Net.Proof.net.Errors

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [peer_sem : google_golang_org.grpc.peer.Assumptions]
variable [insecure_sem : google_golang_org.grpc.credentials.insecure.Assumptions]

/-- The `*strings.Builder` at `b`, as an `io.Writer`: `Write` appends what it is given. -/
private theorem peer_builder_writeSpec (b : Loc) (s : GoString) :
    ⊢ _root_.Perennial.fmt.writeSpec (GF := GF) ⟨go.GoType.PointerType strings.Builder.ty, #b⟩
      (strings.ownBuilder b s) (fun bs _ _ => strings.ownBuilder b (s ++ bs)) := by
  unfold _root_.Perennial.fmt.writeSpec
  iintro %sl %bs %Φ Hb Hsl HΦ
  wp_apply strings.Builder.wp_Write b s sl bs (DFrac.own 1) $$ [$Hb $Hsl] as ⟨Hb, Hsl⟩
  iapply HΦ $$ Hsl Hb

/-- `fmt.Fprintf` with the `*strings.Builder` at `b` as the writer: it appends some string. -/
private theorem peer_wp_Fprintf_builder (b : Loc) (s format : GoString) (sl : GoSlice)
    (xs : List GoInterface) (dq : DFrac) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ sl ↦*{dq} xs ∗
        _root_.Perennial.fmt.argsOk _root_.Perennial.fmt.methodVerbs format xs ∗ strings.ownBuilder b s }}
      (App (App (App (Val (@! _root_.Perennial.fmt.Fprintf))
        (Val #(interface.mkOk (go.GoType.PointerType strings.Builder.ty) #b))) (Val #format)) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); sl ↦*{dq} xs ∗
        ∃ s' : GoString, strings.ownBuilder b (s ++ s') }} := by
  iintro %Φ ⟨#Hfmt, Hsl, Hargs, Hb⟩ HΦ
  wp_apply (_root_.Perennial.fmt.wp_Fprintf _ format sl xs dq (strings.ownBuilder b s)
    (fun bs _ _ => strings.ownBuilder b (s ++ bs))) $$ [Hsl Hargs Hb] as %n %err ⟨Hsl, %s', -, Hb⟩
  · iframe Hsl Hargs Hb
    iexists ⟨go.GoType.PointerType strings.Builder.ty, #b⟩
    isplitr
    · ipureintro; rfl
    iapply peer_builder_writeSpec
  iapply HΦ
  iframe Hsl
  iexists s'
  iexact Hb

theorem peer.Peer.String.wp_proof : peer.Peer.String.spec (GF := GF) (hG := hG) := by
  intro p
  wp_start as Hpb
  iunfold grpcPeerBuf at Hpb
  icases Hpb with ⟨#Hfmt, %pv, Hp, %Hpv⟩
  -- what a written peer's fields are (the zero peer's are `nil`)
  have hA : pv.Addr' = GoInterface.nil ∨ (HasExt Net.netExt ∧
      ∃ a : Loc, pv.Addr' = interface.mkOk (go.GoType.PointerType net.TCPAddr.ty) #a) := by
    rcases Hpv with rfl | ⟨hx, h1, -, -⟩
    · left; rfl
    · rcases h1 with h | h
      · left; exact h
      · right; exact ⟨hx, h⟩
  have hL : pv.LocalAddr' = GoInterface.nil ∨ (HasExt Net.netExt ∧
      ∃ a : Loc, pv.LocalAddr' = interface.mkOk (go.GoType.PointerType net.TCPAddr.ty) #a) := by
    rcases Hpv with rfl | ⟨hx, -, h1, -⟩
    · left; rfl
    · rcases h1 with h | h
      · left; exact h
      · right; exact ⟨hx, h⟩
  have hI : pv.AuthInfo' = GoInterface.nil ∨
      pv.AuthInfo' = interface.mkOk google_golang_org.grpc.credentials.insecure.info.ty
        #(google_golang_org.grpc.credentials.insecure.info.mk
          (google_golang_org.grpc.credentials.CommonAuthInfo.mk (W64 1))) := by
    rcases Hpv with rfl | ⟨-, -, -, h1⟩
    · left; rfl
    · exact h1
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
  ihave Hp := typedPointsto_split _ _ _ $$ Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨HA, HL, HI, -⟩
  wp_auto
  simp only [decide_eq_false Hnn]
  wp_auto
  ihave Hb := strings.ownBuilder_zero _ $$ «$r0»
  wp_apply (strings.Builder.wp_WriteString _ [] go!"Peer{") $$ Hb as Hb
  -- `Addr`
  wp_join iprop(∃ s1 : GoString, "Hb" ∷ strings.ownBuilder «$r0_ptr» s1 ∗
      "HA" ∷ p.[google_golang_org.grpc.peer.Peer, go!"Addr"] ↦ pv.Addr' ∗
      "sb" ∷ sb_ptr ↦ «$r0_ptr» ∗ "p" ∷ p_ptr ↦ p) at next with [Hb HA sb p]
      as ⟨%s1, Hb, HA, sb, p⟩
  · rcases hA with hA | ⟨hx, a, hA⟩
    · rw [hA]
      wp_auto
      ihave Hn := ownSlice_nil (V := GoInterface) (DFrac.own 1)
      wp_apply (peer_wp_Fprintf_builder _ _ _ _ [] _) $$ [Hn Hb] as %n1 %e1 ⟨-, %s2, Hb⟩
      · iframe Hn Hb
        try iframe #
        iapply _root_.Perennial.fmt.argsOk_of_argsWf _root_.Perennial.fmt.ArgsWf.nil
      isplitr
      · ipureintro; rfl
      iexists _
      iframe
    · haveI := hx
      rw [hA]
      wp_auto
      wp_method_call
      unfold _root_.Perennial.net.TCPAddr.String.impl
      wp_auto
      wp_apply net.wp_extAnyString as %sa
      wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.string #sa]
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl, -⟩
      wp_apply (peer_wp_Fprintf_builder _ _ _ _ [interface.mkOk go.string #sa] _) $$ [Hl Hb]
        as %n1 %e1 ⟨-, %s2, Hb⟩
      · iframe Hl Hb
        try iframe #
        iapply _root_.Perennial.fmt.argsOk_of_argsWf
          (_root_.Perennial.fmt.ArgsWf.cons_string sa [] _root_.Perennial.fmt.ArgsWf.nil)
      isplitr
      · ipureintro; rfl
      iexists _
      iframe
  -- `LocalAddr`
  wp_join iprop(∃ s1 : GoString, "Hb" ∷ strings.ownBuilder «$r0_ptr» s1 ∗
      "HL" ∷ p.[google_golang_org.grpc.peer.Peer, go!"LocalAddr"] ↦ pv.LocalAddr' ∗
      "sb" ∷ sb_ptr ↦ «$r0_ptr» ∗ "p" ∷ p_ptr ↦ p) at next with [Hb HL sb p]
      as ⟨%s1, Hb, HL, sb, p⟩
  · rcases hL with hL | ⟨hx, a, hL⟩
    · rw [hL]
      wp_auto
      ihave Hn := ownSlice_nil (V := GoInterface) (DFrac.own 1)
      wp_apply (peer_wp_Fprintf_builder _ _ _ _ [] _) $$ [Hn Hb] as %n1 %e1 ⟨-, %s2, Hb⟩
      · iframe Hn Hb
        try iframe #
        iapply _root_.Perennial.fmt.argsOk_of_argsWf _root_.Perennial.fmt.ArgsWf.nil
      isplitr
      · ipureintro; rfl
      iexists _
      iframe
    · haveI := hx
      rw [hL]
      wp_auto
      wp_method_call
      unfold _root_.Perennial.net.TCPAddr.String.impl
      wp_auto
      wp_apply net.wp_extAnyString as %sa
      wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.string #sa]
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl, -⟩
      wp_apply (peer_wp_Fprintf_builder _ _ _ _ [interface.mkOk go.string #sa] _) $$ [Hl Hb]
        as %n1 %e1 ⟨-, %s2, Hb⟩
      · iframe Hl Hb
        try iframe #
        iapply _root_.Perennial.fmt.argsOk_of_argsWf
          (_root_.Perennial.fmt.ArgsWf.cons_string sa [] _root_.Perennial.fmt.ArgsWf.nil)
      isplitr
      · ipureintro; rfl
      iexists _
      iframe
  -- `AuthInfo`
  wp_join iprop(∃ s1 : GoString, "Hb" ∷ strings.ownBuilder «$r0_ptr» s1 ∗
      "HI" ∷ p.[google_golang_org.grpc.peer.Peer, go!"AuthInfo"] ↦ pv.AuthInfo' ∗
      "sb" ∷ sb_ptr ↦ «$r0_ptr» ∗ "p" ∷ p_ptr ↦ p) at next with [Hb HI sb p]
      as ⟨%s1, Hb, HI, sb, p⟩
  · rcases hI with hI | hI
    · rw [hI]
      wp_auto
      ihave Hn := ownSlice_nil (V := GoInterface) (DFrac.own 1)
      wp_apply (peer_wp_Fprintf_builder _ _ _ _ [] _) $$ [Hn Hb] as %n1 %e1 ⟨-, %s2, Hb⟩
      · iframe Hn Hb
        try iframe #
        iapply _root_.Perennial.fmt.argsOk_of_argsWf _root_.Perennial.fmt.ArgsWf.nil
      isplitr
      · ipureintro; rfl
      iexists _
      iframe
    · rw [hI]
      wp_auto
      wp_method_call
      unfold google_golang_org.grpc.credentials.insecure.info.AuthType.impl
      wp_auto
      generalize hsa : (go!"insecure" : GoString) = sa
      wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.string #sa]
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl, -⟩
      wp_apply (peer_wp_Fprintf_builder _ _ _ _ [interface.mkOk go.string #sa] _) $$ [Hl Hb]
        as %n1 %e1 ⟨-, %s2, Hb⟩
      · iframe Hl Hb
        try iframe #
        iapply _root_.Perennial.fmt.argsOk_of_argsWf
          (_root_.Perennial.fmt.ArgsWf.cons_string sa [] _root_.Perennial.fmt.ArgsWf.nil)
      isplitr
      · ipureintro; rfl
      iexists _
      iframe
  wp_apply (strings.Builder.wp_WriteString _ _ go!"}") $$ Hb as Hb
  wp_apply (strings.Builder.wp_String _ _) $$ Hb as Hb
  iapply HΦ
  iunfold grpcPeerBuf
  iframe Hfmt
  iexists pv
  isplitl [HA HL HI]
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ipureintro; exact Hpv

end proof

end EtcdGrove
end Perennial
