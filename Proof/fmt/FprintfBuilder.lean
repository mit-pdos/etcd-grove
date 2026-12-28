/-
**`fmt.Fprintf` with a `*strings.Builder` as the writer**: it appends some string. For the `String` methods written
that way (grpc's `peer.Peer`, etcd's `membership.RaftCluster`). Moved out of `Peer.String`'s proof (2026-12-28).
-/
module

public import Perennial.Proof.fmt.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.strings.BuilderBasics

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
variable [fmt_sem : _root_.Perennial.fmt.Assumptions] [strings_sem : _root_.Perennial.strings.Assumptions]

/-- The `*strings.Builder` at `b`, as an `io.Writer`: `Write` appends what it is given. -/
theorem fmt.builder_writeSpec (b : Loc) (s : GoString) :
    ⊢ _root_.Perennial.fmt.writeSpec (GF := GF) ⟨go.GoType.PointerType strings.Builder.ty, #b⟩
      (strings.ownBuilder b s) (fun bs _ _ => strings.ownBuilder b (s ++ bs)) := by
  unfold _root_.Perennial.fmt.writeSpec
  iintro %sl %bs %Φ Hb Hsl HΦ
  wp_apply strings.Builder.wp_Write b s sl bs (DFrac.own 1) $$ [$Hb $Hsl] as ⟨Hb, Hsl⟩
  iapply HΦ $$ Hsl Hb

/-- `fmt.Fprintf` with the `*strings.Builder` at `b` as the writer: it appends some string. -/
theorem fmt.wp_Fprintf_builder (b : Loc) (s format : GoString) (sl : GoSlice)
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
    iapply fmt.builder_writeSpec
  iapply HΦ
  iframe Hsl
  iexists s'
  iexact Hb

end proof

end EtcdGrove
end Perennial
