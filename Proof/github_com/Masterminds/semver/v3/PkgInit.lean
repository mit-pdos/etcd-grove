/-
The package-initialization instance of semver: fact `semverInit`, its error variables (`True` until 2026-12-22,
when `StrictNewVersion`, which returns them, was proved over its body). Its imports `strings` and `strconv` since
2026-11-22, prove-ps2-semver: `comparePrerelease`, `comparePrePart`. One home, shared by the server's
`Base.lean` files and the WAL (until 2026-11-15 declared in the lease's `Base.lean` and the WAL's `DepsPkgInit.lean`; notes/wal-lean-integration.md).
-/
module

public import GeneratedProof.github_com.Masterminds.semver.v3
public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.io
public import Perennial.Proof.fmt
public import Perennial.Proof.time
public import Perennial.Proof.sync
public import Perennial.Proof.strings
public import Perennial.Proof.errors
public import Perennial.Proof.sort
public import Perennial.Proof.context
public import Perennial.Proof.bytes
public import Perennial.Proof.strconv.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace github_com.Masterminds.semver.v3

/-- The package's facts: the error variables that `StrictNewVersion` and its helpers return
(`version.go:42-66`) each hold a fixed non-nil error (`errors.New`; `ErrVersionTooLong`, `fmt.Errorf`),
for good. -/
abbrev semverInit : IProp GF :=
  iprop((∃ e : GoInterfaceOk, globalAddr ErrInvalidSemVer ↦□ GoInterface.ok e) ∗
    (∃ e : GoInterfaceOk, globalAddr ErrEmptyString ↦□ GoInterface.ok e) ∗
    (∃ e : GoInterfaceOk, globalAddr ErrInvalidCharacters ↦□ GoInterface.ok e) ∗
    (∃ e : GoInterfaceOk, globalAddr ErrSegmentStartsZero ↦□ GoInterface.ok e) ∗
    (∃ e : GoInterfaceOk, globalAddr ErrInvalidMetadata ↦□ GoInterface.ok e) ∗
    (∃ e : GoInterfaceOk, globalAddr ErrInvalidPrerelease ↦□ GoInterface.ok e) ∗
    (∃ e : GoInterfaceOk, globalAddr ErrVersionTooLong ↦□ GoInterface.ok e))

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.Masterminds.semver.v3 :=
  define_is_pkg_init semverInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.Masterminds.semver.v3 :=
  build_get_is_pkg_init_wf

end github_com.Masterminds.semver.v3

end init

end Perennial
