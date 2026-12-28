/-
**The store's password check, heap-free** (`passwordOkV`; #84 part 2 (a3), moved here 2026-12-22 from the auth-on
view's `SvcOnDefs.lean` and `AuthOnAuthn.lean`, names unchanged): what a successful `CheckPassword` says, in the form
the services' table entries take (`client.etcdAuthenticateSpecWMd`, `etcd_dist.authon.etcdAuthenticateSpecV`), and that
it is `auth.passwordChecked … nil` (`passwordOkV_iff`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Reads

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode

section entries
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The store's password check succeeded, heap-free** (#84 part 2 (a3)): `auth.passwordChecked M u rev nil`'s content
at `.on γa` (`authViewSnap`'s body written out: it is declared over the heap), auth enabled at some recorded state of
`γa` and `rev` the revision of a recorded view in which the user `u` is present
(`passwordOkV_iff`). `passwordChecked`'s error disjunct, false at `nil`, names the auth package's error
variables (`authErrOf`, a `↦□`), which a table entry may not (`etc/heapfree-check.py`). -/
def passwordOkV (γa : auth.AuthNames) (u : GoString) (rev : w64) : IProp GF :=
  iprop(auth.enabledVerdict (.on γa) true ∗ ∃ v : auth.BkView,
    (∃ ja ju jr : Nat, auth.authStateAt γa ja v.atAuth ∗ auth.authStateAt γa ju v.atUsers ∗
      auth.authStateAt γa jr v.atRoles ∗ ⌜0 ≤ ju ∧ 0 ≤ jr ∧ ju ≤ ja ∧ jr ≤ ja⌝) ∗
    ⌜uint.nat rev = v.atAuth.revision ∧ (v.atUsers.users.lookup u).isSome⌝)

end entries

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`passwordOkV` is `passwordChecked … nil`** (the latter's error disjunct is false at `nil`). -/
theorem passwordOkV_iff (γa : auth.AuthNames) (u : GoString) (rev : w64) :
    auth.passwordChecked (GF := GF) (.on γa) u rev GoInterface.nil ⊣⊢ passwordOkV γa u rev := by
  unfold auth.passwordChecked passwordOkV auth.authViewSnap auth.authViewSnapFrom
  constructor
  · iintro (⟨%h, -⟩ | ⟨-, Hv, Hs⟩ | H)
    · exact absurd rfl h
    · iframe Hv Hs
    · -- (#102 item 6) a closed store's answer is `ErrStopped`, not `nil`
      iunfold auth.authStopped at H
      icases H with ⟨⟨%e, -, %he⟩, -⟩
      cases he
  · iintro ⟨Hv, Hs⟩
    iright; ileft
    isplitr
    · ipureintro; rfl
    iframe Hv Hs

end heap

end authon
end etcd_dist
end EtcdGrove
end Perennial
