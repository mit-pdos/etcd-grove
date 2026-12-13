/-
`wal.Exist` over `fsExt` (W12 of `notes/wal-fsext-plan.md`): the main tree's axiom
`Spec/go_etcd_io/etcd/server/v3/storage/wal/Exist.lean` restated with plan §3's binder changes (over
`fsExt`, the WAL layer `walAreaOk`, the area's spine and `walAreaRes`, the call permission, the update at
`walAuMask`, plan §11), the lock token framed and Q4 (b)'s `false` arm (`notes/specs-only/ledger.md`,
2026-11-14). S/ = `server/storage/wal/` at the pin with the local fork patches. Proved in
`Proof/go_etcd_io/etcd/server/v3/storage/wal/Exist.lean`, over the hypotheses of
`ExistCallees.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateFree
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PkgInit
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage.wal

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs WalEnc WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **What `Exist` may answer `false` on**: no WAL, or a fresh, unnamed one (`Create` failed after its
rename and `cleanupWAL` may have moved its directory aside; plan §11, Q4 (b)): fresh, no record written but
`Create`'s (`walNzH d.H = []`, ledger 2026-12-12). -/
def wal.ExistFalseOk (o : Option WalDur) : Prop :=
  o = none ∨ ∃ d, o = some d ∧ WalFs.walNzH d.H = [] ∧ d.named = false

/-- **`Exist(dir)`** (S/util.go:36-42, with the fork's fix `c90b03b56`): `fileutil.ReadDir(dir,
WithExt(".wal"))`; on an error, `!errors.Is(err, os.ErrNotExist)`, else whether a `.wal` name was read.
Under the area discipline (`walAreaRes`: half the area's claim on every WAL name) the area holds at `nm`
the WAL's directory, or nothing when there is no WAL (`WalsAt`, `AbsentNone`), and a WAL's directory
holds its segments at `.wal` names. So `false` means no WAL (or Q4 (b)'s fresh one); `true` claims
nothing (the reads after it fail when there is none). Logically atomic: the state is unchanged,
committed as accessed (the body linearizes before its `ReadDir`, at a ghost step; no client update
needs it inside an `os` call). With the lock token (framed: reading a present WAL's directory takes its
claim out of the parked state, `walParked_lock`, and puts it back; `notes/specs-only/ledger.md`,
2026-11-14). The `false` arm rests on `ENOENT`, which the semantics gives only for a path that does not
resolve (`ExistCallees.lean`). Conversely (2026-11-23, claim #34), with no WAL (`o = none`: the area
holds nothing at `nm`) `Exist` answers `false` when the file system does not fail on `dir`
(`FsNoErrAt`: `ReadDir`'s `open` then fails with `ENOENT`, `NoIoErr`'s `PathErrno`). (R4 item A, 2026-12-05,
`notes/specs-only/ledger.md`) The client's update is crash-aware, in bbolt's `ncAU` shape: built given the
generation's `notCrashed`, which its commit gives back, so that a client whose state rests on a crash-aware
invariant (the server's keep slot, `srvFilesLent`) can open it inside; `Exist` fires it at its start step, where
it holds the token. A plain update gives one (`au_frameR`, the token framed). -/
abbrev wal.Exist.spec (C : WalCodec) (Mr : WalMarshal) : Prop :=
  ∀ (R : Roots) (jr : Ino) (r dir nm : GoString) (qp : Qp) (Q : Option WalDur → IProp GF) (ic : Nat),
  InArea r dir nm → NameOk nm →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
      WalFs.walAreaOk C Mr R jr r ∗ osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗ osCallPerm (callKey R r) 1 ∗
      WalFs.walUnlockedTok ∗
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI dir ic o }> @ walAuMask, ∅
          <{ WalFs.walDirIsI dir ic o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q o }>) }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #dir))
  {{ (b : Bool), RET #b; osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗ osCallPerm (callKey R r) 1 ∗
      WalFs.walUnlockedTok ∗ ∃ o : Option WalDur, Q o ∗ ⌜b = false → wal.ExistFalseOk o⌝ ∗
        ⌜o = none → FsNoErrAt dir → b = false⌝ }}

/-- **`Exist(dir)` keeping its `false` arm's area resource** (2026-12-11, d4 decision "Create: error-free (a)", E1;
`notes/specs-only/ledger.md`): `wal.Exist.spec` with the program's part of the area given back as
`walAreaResFree jr nm` on `false` (`nm` in the program's area claim, nothing there, not registered: what
`wal.Create.specNE` starts from), `walAreaRes jr` on `true`. The core proves it; `wal.Exist.spec` weakens it
(`walAreaResFree_res`). -/
abbrev wal.Exist.specFree (C : WalCodec) (Mr : WalMarshal) : Prop :=
  ∀ (R : Roots) (jr : Ino) (r dir nm : GoString) (qp : Qp) (Q : Option WalDur → IProp GF) (ic : Nat),
  InArea r dir nm → NameOk nm →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
      WalFs.walAreaOk C Mr R jr r ∗ osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗ osCallPerm (callKey R r) 1 ∗
      WalFs.walUnlockedTok ∗
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI dir ic o }> @ walAuMask, ∅
          <{ WalFs.walDirIsI dir ic o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q o }>) }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #dir))
  {{ (b : Bool), RET #b; osPathS R r (DFrac.own qp) jr ∗
      ((⌜b = true⌝ ∗ walAreaRes jr) ∨ (⌜b = false⌝ ∗ WalFs.walAreaResFree jr nm)) ∗ osCallPerm (callKey R r) 1 ∗
      WalFs.walUnlockedTok ∗ ∃ o : Option WalDur, Q o ∗ ⌜b = false → wal.ExistFalseOk o⌝ ∗
        ⌜o = none → FsNoErrAt dir → b = false⌝ }}

open Iris.ProofMode in
/-- **A resource framed into an atomic update's commit** (a fact of Iris's atomic updates: the frame comes back on
an abort with the update, and with the commit): how a plain client gives `wal.Exist.spec`'s crash-aware update,
`R := notCrashed`. -/
theorem au_frameR {X : Type} (α β Q : X → IProp GF) (E : CoPset) (R : IProp GF) :
    (AU <{ ∃∃ x : X, α x }> @ E, ∅ <{ β x, COMM Q x }>) ∗ R ⊢
      AU <{ ∃∃ x : X, α x }> @ E, ∅ <{ β x, COMM R ∗ Q x }> := by
  iintro ⟨Hau, HR⟩
  iauintro
  unfold atomic_acc
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hacc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  icases Hacc with ⟨%x, Hα, Hcl⟩
  imodintro
  iexists x
  iframe Hα
  isplit
  · iintro Hα
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ Hα with Hau
    imodintro
    iframe Hau HR
  · iintro Hβ
    icases Hcl with ⟨-, Hco⟩
    imod Hco $$ Hβ with HQ
    imodintro
    iframe HR HQ

open Iris.ProofMode in
/-- **A plain update is a crash-aware one** (`au_frameR` at `R := notCrashed`): what a plain client of
`wal.Exist.spec` passes. -/
theorem wal.Exist.au_nc (dir : GoString) (ic : Nat) (Q : Option WalDur → IProp GF) :
    (AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI dir ic o }> @ walAuMask, ∅
        <{ WalFs.walDirIsI dir ic o, COMM Q o }>) ⊢
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI dir ic o }> @ walAuMask, ∅
          <{ WalFs.walDirIsI dir ic o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q o }>) := by
  iintro Hau Hnc
  iapply au_frameR $$ [Hau Hnc]
  iframe Hau Hnc

end spec

end EtcdGrove
end Perennial
