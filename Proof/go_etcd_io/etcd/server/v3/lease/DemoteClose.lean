/-
The close of the lessor's current `demotec` (prove-ps2-lease, 2026-11-21; lease-fix11pin, 2026-12-08:
moved here out of `lessor__Demote.lean`, the name and statement unchanged, when `Promote` started to
close the channel it replaces, fork `lease-fix11` 73400ee, `notes/lease-fix11-demotec.md`). Both
`Demote` and `Promote` close it under the write lock: the token of the current channel out of the
lessor's `demotec` invariant (`demoteOuter`), through the ghost variable the lock holds the other
half of (`demoteTie`), the variable set to `nil`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LessorLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`close(dc)` of the lessor's current `demotec`** `dc` (not nil), with the lock's half of its
ghost variable `γd`: the token out of `demoteOuter` (the variable set to `nil` there), then the
close, which puts the token into the channel's invariant. -/
theorem demote_close {ty : go.GoType} {dir : go.ChanDir}
    [ty ↓u go.ChannelType dir (go.StructType [])] (dc : GoChan) (γd : GName) (hdc : dc ≠ chan.nil) :
    {{ £ 1 ∗ ghostVar (GF := GF) γd (1 : Qp).half dc ∗ inv demoteOuterN (demoteOuter γd) }}
      (App (Val #(functions go.close [ty])) (Val #dc))
    {{ RET #(); ghostVar γd (1 : Qp).half chan.nil }} := by
  iintro %Φ ⟨Hlc, Hv, #Hout⟩ HΦ
  iapply fupd_wp
  iinv Hout with Ho Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑demoteOuterN) $$ Hlc Ho with Ho
  iunfold demoteOuter at Ho
  icases Ho with ⟨%dc', Hv', Hor⟩
  ihave %Heq := ghostVar_agree _ _ _ _ _ $$ Hv Hv'
  subst Heq
  icases Hor with (%Hnil | ⟨%γt, #Hrecv, Htok⟩)
  · exact absurd Hnil hdc
  imod ghostVar_update_halves chan.nil _ _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod Hclose $$ [Hv'] with -
  · inext; iunfold demoteOuter; iexists chan.nil; iframe Hv'; ileft; ipureintro; rfl
  imodintro
  iunfold onceRecv at Hrecv
  icases Hrecv with ⟨%γc, #Hch, #Hci⟩
  iapply chan.wp_close (ct := ty) (V := Unit) dc γc $$ Hch
  iintro _
  unfold closeAu
  iapply ncfupd_of_fupd
  iinv Hci with Hi Hclose2
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iunfold onceChanInv at Hi
  icases Hi with ⟨%st, Hc, Hs⟩
  iexists st
  iframe Hc
  rcases st with _ | _ | _ | _ | _ | _ | (_ | ⟨_, _⟩)
  all_goals dsimp only
  case Idle =>
    iintro Hc
    imod Hmask with -
    imod Hclose2 $$ [Hc Htok] with -
    · inext; iunfold onceChanInv; iexists .Closed []; dsimp only; iframe Hc Htok; imodintro; itrivial
    imodintro
    iapply HΦ $$ Hv
  case Closed.nil =>
    icases Hs with ⟨Hs, -⟩
    iapply (token_exclusive γt) $$ Htok Hs
  all_goals first | itrivial | (iexfalso; iexact Hs)

end proof

end EtcdGrove
end Perennial
