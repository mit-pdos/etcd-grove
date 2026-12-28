/-
**A resource lent to a `GoAttach` goroutine, back after `wg.Wait()`** (#102 item 6, C0, 2026-12-22).
Lean-first.

`GoAttach` drops its goroutine's resources when `stopping` is already closed (`GoAttach.spec`), so a
resource that `run`'s shutdown must get back cannot be one of them: it stays in an invariant, and the
goroutine takes it out while it runs. `goLoanInv γg R` holds `R`; or, while the goroutine has it, the
goroutine's receipt `goPending γg` (it lends its level 1 for level 0 for its life, `goAttach_lend0`);
or, once the shutdown took `R`, the shutdown's token with `goNoPending γg`. After `Wait` no receipt is
left (`goNoPending`), so `R` is in the invariant (`goLoan_reclaim`), whether the goroutine ran, never
started or never took `R`.

(2026-12-27) The holder is one of three kinds (`goLoanHolder`): a goroutine `GoAttach` started (`goPending`), an attached
request (`goAttached`), or anyone on a server that is never stopped (`goNeverStops`). `goNoPending` excludes each.

Used for the requests' readers (`InvReqRd.lean`) and the hash monitors' store reader tokens (`srvMonTicket`, `srvMonOwed`, `SnapOwnL.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GoAttachSwap

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- **The kinds of a loan's borrower**. -/
inductive LoanKind where
  | pending
  | attached
  | never

/-- The kind in the loan's ghost variable (`0`: not lent). -/
def LoanKind.code : LoanKind → Nat
  | .pending => 1
  | .attached => 2
  | .never => 3

instance : Inhabited LoanKind := ⟨.pending⟩

theorem LoanKind.code_pos (k : LoanKind) : k.code ≠ 0 := by cases k <;> simp [LoanKind.code]

theorem LoanKind.code_inj {k k' : LoanKind} (h : k.code = k'.code) : k = k' := by
  cases k <;> cases k' <;> simp [LoanKind.code] at h ⊢

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The loan's invariant's namespace. -/
def goLoanN : Namespace := nroot.@"srvGoLoan"

/-- **What a borrower leaves for `R`**: by its kind, its receipt as a goroutine of `GoAttach`'s, its receipt as an
attached request, or that the server is never stopped (persistent). -/
def goLoanHolder (γg : GoNames) : LoanKind → IProp GF
  | .pending => goPending γg
  | .attached => goAttached γg
  | .never => goNeverStops γg

/-- **The loan's invariant** (see the file header): `b` says who has `R`, if anyone. -/
def goLoanInv (γg : GoNames) (R : IProp GF) (γv γo : GName) : IProp GF :=
  iprop(∃ b : Nat, ghostVar γv (1 : Qp).half b ∗
    (⌜b = 0⌝ ∗ (R ∨ goNoPending γg ∗ token γo) ∨ ∃ k : LoanKind, ⌜b = k.code⌝ ∗ goLoanHolder γg k))

instance goLoanHolder_timeless (γg : GoNames) (k : LoanKind) : Timeless (goLoanHolder (GF := GF) γg k) := by
  cases k <;> (unfold goLoanHolder; infer_instance)

/-- **The goroutine's right to take `R`**; dropping it (`GoAttach` after the stop) loses nothing. -/
def goLoanTicket (γg : GoNames) (R : IProp GF) : IProp GF :=
  iprop(∃ γv γo : GName, inv goLoanN (goLoanInv γg R γv γo) ∗ ghostVar γv (1 : Qp).half (0 : Nat))

/-- **A borrower of kind `k` has `R`** and gives it back for what it left. -/
def goLoanOutK (γg : GoNames) (k : LoanKind) (R : IProp GF) : IProp GF :=
  iprop(∃ γv γo : GName, inv goLoanN (goLoanInv γg R γv γo) ∗ ghostVar γv (1 : Qp).half k.code)

/-- **The goroutine has `R`** and gives it back for its receipt. -/
abbrev goLoanOut (γg : GoNames) (R : IProp GF) : IProp GF := goLoanOutK γg .pending R

/-- **The lender's right to `R` once `Wait` returned.** -/
def goLoanOwed (γg : GoNames) (R : IProp GF) : IProp GF :=
  iprop(∃ γv γo : GName, inv goLoanN (goLoanInv γg R γv γo) ∗ token γo)

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

theorem goLoan_alloc (γg : GoNames) (R : IProp GF) (Em : CoPset) :
    R ⊢ |={Em}=> goLoanTicket γg R ∗ goLoanOwed γg R := by
  iintro HR
  imod ghostVar_alloc (GF := GF) (0 : Nat) with ⟨%γv, Hv⟩
  icases (ghostVar_split_half γv 1 (0 : Nat)).1 $$ Hv with ⟨Hv1, Hv2⟩
  imod token_alloc (GF := GF) with ⟨%γo, Ho⟩
  imod inv_alloc goLoanN Em (goLoanInv γg R γv γo) $$ [HR Hv1] with #Hinv
  · inext
    unfold goLoanInv
    iexists 0
    iframe Hv1
    ileft
    isplitr
    · ipureintro; rfl
    ileft; iexact HR
  imodintro
  isplitl [Hv2]
  · unfold goLoanTicket; iexists γv, γo; iframe Hv2; iexact Hinv
  · unfold goLoanOwed; iexists γv, γo; iframe Ho; iexact Hinv

/-- Once `Wait` returned, no borrower of any kind is left. -/
theorem goNoPending_holder (γg : GoNames) (k : LoanKind) :
    goNoPending (GF := GF) γg ∗ goLoanHolder γg k ⊢ False := by
  cases k with
  | pending => exact goNoPending_pending γg
  | attached => exact goNoPending_attached γg
  | never =>
    iintro ⟨Hn, Hh⟩
    iunfold goNoPending at Hn
    icases Hn with ⟨-, -, Hs⟩
    simp only [goLoanHolder]
    iapply goStopped_never γg
    iframe Hs Hh

/-- **A borrower takes `R`**, what its kind leaves in its place (the shutdown has not taken it: it does so only once
no borrower is left). -/
theorem goLoan_takeK (γg : GoNames) (k : LoanKind) (R : IProp GF) :
    goLoanTicket γg R ∗ goLoanHolder γg k ⊢ |={⊤}=> ▷ R ∗ goLoanOutK γg k R := by
  iintro ⟨Ht, Hp⟩
  iunfold goLoanTicket at Ht
  icases Ht with ⟨%γv, %γo, #Hinv, Hv⟩
  iinv Hinv with Hi Hclose
  iunfold goLoanInv at Hi
  icases Hi with ⟨%b, >Hb, Hi⟩
  ihave %Hag := ghostVar_agree γv _ _ _ _ $$ Hv Hb
  subst Hag
  icases Hi with (⟨-, (HR | ⟨>#Hn, -⟩)⟩ | ⟨%k', >%Hf, -⟩)
  · imod ghostVar_update_halves k.code γv _ _ $$ Hv Hb with ⟨Hv, Hb⟩
    imod Hclose $$ [Hb Hp] with -
    · inext
      iunfold goLoanInv
      iexists k.code
      iframe Hb
      iright
      iexists k
      iframe Hp
      ipureintro; rfl
    imodintro
    iframe HR
    iunfold goLoanOutK
    iexists γv, γo
    iframe Hv; iexact Hinv
  · iexfalso
    iapply goNoPending_holder γg k
    iframe Hn Hp
  · exact absurd Hf.symm k'.code_pos

/-- **The goroutine takes `R`**, its receipt in its place. -/
theorem goLoan_take (γg : GoNames) (R : IProp GF) :
    goLoanTicket γg R ∗ goPending γg ⊢ |={⊤}=> ▷ R ∗ goLoanOut γg R :=
  goLoan_takeK γg .pending R

/-- **A borrower gives `R` back**, what it left returned. -/
theorem goLoan_returnK (γg : GoNames) (k : LoanKind) (R : IProp GF) :
    goLoanOutK γg k R ∗ ▷ R ⊢ |={⊤}=> goLoanHolder γg k ∗ goLoanTicket γg R := by
  iintro ⟨Ht, HR⟩
  iunfold goLoanOutK at Ht
  icases Ht with ⟨%γv, %γo, #Hinv, Hv⟩
  iinv Hinv with Hi Hclose
  iunfold goLoanInv at Hi
  icases Hi with ⟨%b, >Hb, Hi⟩
  ihave %Hag := ghostVar_agree γv _ _ _ _ $$ Hv Hb
  subst Hag
  icases Hi with (⟨>%Hf, -⟩ | ⟨%k', >%Hk, >Hp⟩)
  · exact absurd Hf k.code_pos
  obtain rfl := LoanKind.code_inj Hk
  imod ghostVar_update_halves (0 : Nat) γv _ _ $$ Hv Hb with ⟨Hv, Hb⟩
  imod Hclose $$ [Hb HR] with -
  · inext
    iunfold goLoanInv
    iexists 0
    iframe Hb
    ileft
    isplitr
    · ipureintro; rfl
    ileft; iexact HR
  imodintro
  iframe Hp
  iunfold goLoanTicket
  iexists γv, γo
  iframe Hv; iexact Hinv

/-- **The goroutine gives `R` back**, its receipt returned (for `goAttach_return0` and its `Done`). -/
theorem goLoan_return (γg : GoNames) (R : IProp GF) :
    goLoanOut γg R ∗ ▷ R ⊢ |={⊤}=> goPending γg ∗ goLoanTicket γg R :=
  goLoan_returnK γg .pending R

/-- **The shutdown takes `R` back** once `Wait` returned: no goroutine has it. -/
theorem goLoan_reclaim (γg : GoNames) (R : IProp GF) :
    goLoanOwed γg R ∗ goNoPending γg ⊢ |={⊤}=> ▷ R := by
  iintro ⟨Ht, #Hn⟩
  iunfold goLoanOwed at Ht
  icases Ht with ⟨%γv, %γo, #Hinv, Ho⟩
  iinv Hinv with Hi Hclose
  iunfold goLoanInv at Hi
  icases Hi with ⟨%b, >Hb, Hi⟩
  icases Hi with (⟨>%Hf, (HR | ⟨-, >Ho'⟩)⟩ | ⟨%k, -, >Hp⟩)
  · imod Hclose $$ [Hb Ho] with -
    · inext
      iunfold goLoanInv
      iexists b
      iframe Hb
      ileft
      isplitr
      · ipureintro; exact Hf
      iright
      iframe Ho Hn
    imodintro
    iexact HR
  · iexfalso; iapply token_exclusive γo $$ Ho Ho'
  · iexfalso
    iapply goNoPending_holder γg k
    iframe Hn Hp

end lemmas

end EtcdGrove
end Perennial
