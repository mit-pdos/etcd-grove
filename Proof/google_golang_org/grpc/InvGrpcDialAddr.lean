/-
**A connection attempt's errors** (#81 group C, the dialer `ClientConn.dialAddr` of
`models/grpc/model_clientconn.go`): `dialAddr` returns `connectionError{Desc: "..." + err.Error()}`
for the error `err` of each step that failed, so each such error has an `Error()` (`net.errStr`):

* `dialErr_errStr`: `net.DialTimeout`'s (`Net/Spec/net/DialTimeout.lean`): an `*OpError` of the
  operation `"dial"` around an `*os.SyscallError`, `net`'s `errTimeout`'s value or
  `poll.ErrDeadlineExceeded`'s, all `net`'s own errors (`netOwnErr`);
* `wireReadErr_errStr`: a failed read's (`wireReadErr`, `readFrameKind`'s): `io.EOF`,
  `io.ErrUnexpectedEOF` (`errors.New`'s, from `io`'s package fact) or the `Read`'s `*OpError`.

(A failed `Write`'s is `net.resErr_errStr`'s.)

And the vocabulary of the attempt's result channel (`getTransportConn`'s `ch`, a future,
Perennial's `Chan/Idioms/Future`: the dialer goroutine fulfils it once, its one reader is
`getTransportConn`'s `select` or `abandonDial`): `dialResult`'s `Pos.Countable` instance, and
`dialConnOk c`, what `abandonDial` needs of a result's connection (`nil`, or the dialer's end of a
connection of the protocol library, which it closes: `close_au`). No axiom.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcRead
public import Net.Proof.net.OpErrorMsg

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

instance dialResult_countable [GooseExts] : Pos.Countable google_golang_org.grpc.dialResult :=
  .ofInjective (fun x => Pos.Countable.encode (x.conn', x.authInfo', x.err'))
    (by intro a b h; have h := Pos.encode_inj h; cases a; cases b; simp_all)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **A dial result's connection that can be closed** (persistent): `nil`, or the dialer's end
(`net.isConn c cn false a`) of a connection of the protocol library (`connIs cn`). -/
def dialConnOk (c : GoInterface) : IProp GF :=
  iprop(⌜c = interface.nil⌝ ∨
    ∃ (cn : Nat) (a : GoString), net.isConn (GF := GF) c cn false a ∗ connIs (Gg := hG.goose_globalGS) cn)

instance dialConnOk_persistent (c : GoInterface) : Persistent (dialConnOk (GF := GF) c) := by
  unfold dialConnOk; infer_instance

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]

/-- **`net.DialTimeout`'s error has an `Error()`**: an `*OpError` of `"dial"` (no `Source`, the
`Addr` a `net.netAddr`) around an `*os.SyscallError` or one of the timeouts `et` (`errTimeout`'s value,
a `*timeoutError` by `net`'s package fact) and `ed` (`poll.ErrDeadlineExceeded`'s, an
`*DeadlineExceededError` by `internal/poll`'s). -/
theorem dialErr_errStr (x e err et ed : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.net ∗ globalAddr net.errTimeout ↦□ et ∗
        globalAddr internal.poll.ErrDeadlineExceeded ↦□ ed ∗ net.netAddr x ∗
        net.opErr go!"dial" interface.nil x e err ∗
        (net.sysErr (fun _ => True) e ∨ ⌜e = et ∨ e = ed⌝) ⊢
      net.errStr err := by
  iintro ⟨#Hnet, #Het, #Hed, #Hx, #Hop, #He⟩
  ihave #Hown : net.netOwnErr (GF := GF) e $$ []
  · icases He with (#Hs | %Hee)
    · unfold net.netOwnErr; iright; iright; iright; iexact Hs
    · rcases Hee with rfl | rfl
      · ihave #Hi : net.isInit (GF := GF) $$ []
        · with_unfolding_all iapply isPkgInit_access (PROP := IProp GF) pkg_id.net $$ Hnet
        icases Hi with ⟨-, -, %p, #Ht⟩
        icombine Het Ht gives %h
        subst h
        unfold net.netOwnErr; iright; iright; ileft
        iexists p; ipureintro; rfl
      · ihave #Hpoll : isPkgInit (PROP := IProp GF) pkg_id.internal.poll $$ []
        · iPkgInit
        ihave %Htyped := net.edTyped_of_poll _ $$ [Hpoll Hed]
        · iframe Hpoll Hed
        obtain ⟨p, hp⟩ := Htyped _ rfl
        unfold net.netOwnErr; iright; ileft
        iexists p; ipureintro; exact hp
  ihave #Hes := net.netOwnErr_errStr e $$ Hown
  unfold net.opErr
  icases Hop with ⟨%pe, %nw, ⟨%Herr, -⟩, #Hpe⟩
  subst Herr
  ihave #Hok : net.opErrMsgOk (GF := GF) (net.OpError.mk go!"dial" nw interface.nil x e) $$ []
  · unfold net.opErrMsgOk
    iframe Hes
    isplitr
    · iapply net.addrOrNil_nil
    · iapply net.addrOrNil_addr $$ Hx
  unfold net.errStr
  iexists ⟨go.GoType.PointerType net.OpError.ty, #pe⟩
  isplitr
  · ipureintro; rfl
  imodintro
  iintro #Hsys
  rw [_root_.Perennial.fmt.stringMethodSpec_unfold]
  imodintro
  iintro %Φ HΦ
  iapply net.OpError.Error.wp_proof $$ Hpe Hok Hsys
  inext
  iintro %msg -
  iapply HΦ

/-- **A failed read's error has an `Error()`** (`wireReadErr`): `io.EOF`'s and
`io.ErrUnexpectedEOF`'s values are `errors.New`'s (`io`'s package fact), the `Read`'s `*OpError` is
`net.resErr_errStr`'s. -/
theorem wireReadErr_errStr [_root_.Perennial.io.Assumptions] (la ra eof ueof ed err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗ globalAddr io.EOF ↦□ eof ∗
        globalAddr io.ErrUnexpectedEOF ↦□ ueof ∗ wireReadErr la ra eof ueof ed err ⊢
      net.errStr err := by
  iintro ⟨#Hio, #Heof, #Hueof, #HE⟩
  unfold wireReadErr
  icases HE with (%H | ⟨%k, #HE⟩)
  · ihave #Hi := io.isInit_access $$ Hio
    icases Hi with ⟨-, -, -, -, HEOF, HUEOF, -⟩
    unfold errors.newVar
    icases HEOF with ⟨%x1, #Hx1, -, #Hw1⟩
    icases HUEOF with ⟨%x2, #Hx2, -, #Hw2⟩
    icombine Heof Hx1 gives %H1
    icombine Hueof Hx2 gives %H2
    subst H1 H2
    rcases H with H | H <;> subst H
    · iapply net.errStr_of_wp ⟨go.GoType.PointerType errors.errorString.ty, #x1⟩ _ $$ Hw1
    · iapply net.errStr_of_wp ⟨go.GoType.PointerType errors.errorString.ty, #x2⟩ _ $$ Hw2
  · iapply net.resErr_errStr $$ HE

end laws

end EtcdGrove
end Perennial
