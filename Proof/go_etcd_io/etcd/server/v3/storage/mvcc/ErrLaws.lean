/-
Laws of mvcc's error variables, for clients outside the package: they take what they need of an
error variable from here instead of destructuring `mvccInit` (`Base.lean`), whose conjuncts move
when a variable is added. (The compactor pilot's phase 3, 2026-10-27: its `Run` proofs reached
`ErrCompacted` by `mvccInit`'s 31st conjunct.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Base
public import Proof.errors.NewVar
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **`ErrCompacted`** is a fixed pointer error, which `errors.Is` can take as a target: the cell
holds it (read-only), and it is a pointer error (`errors.New`'s `*errorString`). -/
theorem mvcc.ErrCompacted_target :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      ∃ e : GoInterfaceOk, globalAddr ErrCompacted ↦□ GoInterface.ok e ∗
        ⌜_root_.Perennial.errors.IsPointerError e⌝ := by
  iintro #Hp
  ihave Hmi : (mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hmi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HnvC, -⟩
  iunfold EtcdGrove.errorsNewVar at HnvC
  icases HnvC with ⟨%x, #Hx, -⟩
  iexists _
  iframe Hx
  ipureintro
  exact (EtcdGrove.errorString_leaf x).1

/-- **A `HashByRev` error's `Error()` returns** (#85 hashkv3, 2026-12-05: the peer handler
`/members/hashkv` answers `http.Error(w, err.Error(), 400)`): a non-`nil` `hashErrOk` error is
`ErrCompacted`'s or `ErrFutureRev`'s value, an `errors.New` error, whose `Error()` returns its
message. -/
theorem mvcc.hashErrOk_error (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ⊢
      mvcc.hashErrOk err -∗ ∃ ei : GoInterfaceOk, ⌜err = GoInterface.ok ei⌝ ∗
        □ ∀ Φ : val → IProp GF, ▷ (∀ m : GoString, Φ #m) -∗
          WP (App (Val #(methods ei.ty go!"Error" ei.v)) (Val #())) {{ Φ }} := by
  iintro #Hp #He
  ihave Hmi : (mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hmi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HnvC, #HnvF, -⟩
  iunfold EtcdGrove.errorsNewVar at HnvC HnvF
  icases HnvC with ⟨%xc, #Hxc, #HEc⟩
  icases HnvF with ⟨%xf, #Hxf, #HEf⟩
  iunfold mvcc.hashErrOk at He
  icases He with (%Hn | #He | #He)
  · exact absurd Hn hne
  · icombine He Hxc gives %Heq
    subst Heq
    iexists ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #xc⟩
    isplitr
    · ipureintro; rfl
    iintro !> %Φ HΦ
    iapply HEc
    inext
    iapply HΦ
  · icombine He Hxf gives %Heq
    subst Heq
    iexists ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #xf⟩
    isplitr
    · ipureintro; rfl
    iintro !> %Φ HΦ
    iapply HEf
    inext
    iapply HΦ

end laws

end EtcdGrove
end Perennial
