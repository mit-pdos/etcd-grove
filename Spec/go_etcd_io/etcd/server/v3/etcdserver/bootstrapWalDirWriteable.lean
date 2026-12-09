/-
**`fileutil.IsDirWriteable(cfg.WALDir())` at a restart** (`bootstrap.go`'s `haveWAL` branch, after
`bootstrapBackend`; bootstrap restart S5, gap G9, 2026-12-03, a named `?` law by the coordinator's decision):
on the restart's WAL area `a` (its files `walFilesRT`, nothing purged, maybe torn, and the area's share
`walAreaHeld`), `IsDirWriteable(a.dir)` (`client/pkg/fileutil/fileutil.go`: `os.WriteFile(dir/.touch, "",
PrivateFileMode)`, then `os.Remove(dir/.touch)`) returns some error, printable or nil (`fmtErrorOkOrNil`, as
`fileutil.IsDirWriteable.spec` gives; `bootstrap` wraps it with `%w`: G11, 2026-12-03), and leaves the files and
the share as they were. `bootstrap` returns on its error.

Why it is true of Go: `.touch` is not a WAL segment name (`*.wal`) nor the lock name; the files' state
(`walDiskAtI`: the segments and their bytes) records only the WAL's names, and a successful call removes the
`.touch` it wrote (a failed one may leave it, which no reader of the WAL looks at: `readWALNames` keeps only
`.wal` names). Proved (2026-12-04, option (A)) in
`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapWalDirWriteable.lean`, over the canonical
`fileutil.IsDirWriteable.spec` with the WAL invariant as the lender of the probe's steps (`WalFs.walTouch_lend`,
`Proof/go_etcd_io/etcd/server/v3/storage/wal/TouchLend.lean`: the probe's create and remove committed inside the `os`
calls' updates with the WAL invariant open; hNS H7, N2-os item 5 rev. 9), linked in the server's link over the WAL
Link's result. Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.fileutil
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalDefs
public import Spec.fmt.ErrorOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. (S6, G9b, 2026-12-03, provisional: `notes/bootstrap-restart-s6.md`, Packet (S6)) Stated
over the WAL's pieces at one incarnation `i` and durable state `d` (the segments `walDiskAtI`, their names
`walNamed`, the unlocked token and the directory's call permission), which it gives back as they were: what any
form of the files holds (`bootstrapWalDirWriteable.specAt`, its instances `specAt_RT` at the crash contract's files
and `specAt_Torn` at the torn ones, which keep their incarnation and its `walTornI`). -/
abbrev bootstrapWalDirWriteable.spec : Prop :=
  ∀ (a : WalA GF) (i : Nat) (d : WalDur) (qp : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
        iprop(WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗ WalFs.walUnlockedTok ∗
          Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half)) ∗
      walAreaHeld a qp }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #a.dir))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
        iprop(WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗ WalFs.walUnlockedTok ∗
          Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half)) ∗
      walAreaHeld a qp }}

/-- (S6, G9b) **`IsDirWriteable` at a form of the files**, giving the form back as it was. -/
abbrev bootstrapWalDirWriteable.specAt (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) : Prop :=
  ∀ (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      Fw a id cid σ Hs ∗ walAreaHeld a qp }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #a.dir))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ Fw a id cid σ Hs ∗ walAreaHeld a qp }}

/-- (S6, G9b) **The law before G9b**: at the crash contract's files (nothing purged, maybe torn), the same statement
as the law's text before. -/
theorem bootstrapWalDirWriteable.specAt_RT (h : bootstrapWalDirWriteable.spec (GF := GF) (hG := hG)) :
    bootstrapWalDirWriteable.specAt (GF := GF) (hG := hG) walFilesRT := by
  intro a id cid σ Hs qp
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, Hf, Harea⟩ HΦ
  unfold walFilesRT
  icases Hf with ⟨%i, %d, Hd, #Hn, Hu, Hc, %hf⟩
  wp_apply (h a i d qp) $$ [Hd Hu Hc Harea] as %err ⟨#He, ⟨Hd, -, Hu, Hc⟩, Harea⟩
  · iframe Hd Hu Hc Harea; try iframe #
  iapply HΦ
  iframe He Harea
  iexists i, d
  iframe Hd Hn Hu Hc
  ipureintro; exact hf

/-- (S6, G9b) **At the torn files**, the incarnation and its `walTornI` kept. -/
theorem bootstrapWalDirWriteable.specAt_Torn (h : bootstrapWalDirWriteable.spec (GF := GF) (hG := hG)) :
    bootstrapWalDirWriteable.specAt (GF := GF) (hG := hG) walFilesTorn := by
  intro a id cid σ Hs qp
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, Hf, Harea⟩ HΦ
  unfold walFilesTorn
  icases Hf with ⟨%i, %d, Hd, #Hn, Hu, Hc, %hf, Ht⟩
  wp_apply (h a i d qp) $$ [Hd Hu Hc Harea] as %err ⟨#He, ⟨Hd, -, Hu, Hc⟩, Harea⟩
  · iframe Hd Hu Hc Harea; try iframe #
  iapply HΦ
  iframe He Harea
  iexists i, d
  iframe Hd Hn Hu Hc Ht
  ipureintro; exact hf

end spec

end EtcdGrove
end Perennial
