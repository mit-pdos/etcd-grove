/-
(bootstrap restart S5, 2026-12-03, seventh session; `notes/bootstrap-restart-s5.md`, "The torn arm") **`bootstrapBackend`'s
restart arm at a form `Fw` of the WAL's files**: `bootstrapBackend.spec`'s `haveWAL = true` case with `Fw a id cid σ
Hs` in place of `walFilesR a id cid σ Hs` (pre and post), everything else as there; (bootstrap restart S6, 2026-12-03,
the fold of P1: `notes/bootstrap-restart-s6.md`) parametrized as `recoverSnapshot.specAt` is, by `nt` (the files not
torn), the torn law's persistent input `Ph` and the revival's token `Tk`, with the revival's take and the torn
outcome. One proof for every form: `bootstrapBackend.wp_proofRestartAt` (`Proof/.../bootstrapBackend.lean`).

At `nt`, `Fw := walFilesR` (nothing purged, not torn), `Ph`, `Tk` trivial it is `bootstrapBackend.spec`'s restart arm
(`bootstrapBackend.specRestartAt_R`). At `nt`, `Fw := walFilesRT` (maybe torn: what the crash contract's files are) it is
**the torn arm's obligation** of `bootstrap`'s restart (`bootstrapBackend.tornObl`, false of Go); at `nt` false,
`walFilesRT`, the member's snapshot directory's handle and `snapSaved` it is its replacement,
`bootstrapBackend.specRestartT` (proved). The one step of the restart that
needs the files not torn is `bootstrapBackend`'s `recoverSnapshot` (on a torn incarnation
`ValidSnapshotEntries`' list is any list, so the recovery branch may be taken at a pair above the backend's index
with no `.snap.db` held; `RestartSnaps.lean`'s header). Not a hypothesis of any linked result: the restart's core
(`bootstrap.specRestartBranch`) is stated for every `Fw` below `walFilesRT` with this spec. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRO

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- See the file header. (S6, the fold of P1) What the form adds, as `recoverSnapshot.specAt`:
* premises, when the files may be torn (`nt` false): a backend file (`D ≠ ∅`: the torn law reads the opened backend's
  meta keys), the member's WAL directory (`srvWalDirOf`), `storage.snapOpensOk` (a revival's recovery opens a
  `.snap.db`);
* pre: the torn law's persistent input `Ph` at the data directory, and the revival's **take**: given the token `Tk j`
  of a pair index `j` above the backend's and the files' base index, and a later credit, an update (that may use the
  crash token) that takes the `.snap.db` of index `j` (held, `snapHeld`, at some data `Dj` and taker's resource), with
  its meta keys at `j` and its stored pair committed (or `j = 0`): what a revival needs to make its backend's names.
  At the crash contract's files the caller makes it from the directory's handle, its removal counter and its images
  (`snapDir_take`, `snapRmM_take`);
* post: (`nt` false) the files torn, and a backend whose snapshot is at a pair `s` above the files' base index:
  everything after `bootstrapBackend` in the restart refutes it (it reaches `openWALFromSnapshot`, which `Fatal`s on the
  torn incarnation), so the new backend's resources are dropped. -/
abbrev bootstrapBackend.specRestartAt (nt : Bool)
    (Fw : WalA GF → w64 → w64 → StorContents → WalHist → IProp GF) (Ph : GoString → IProp GF)
    (Tk : w64 → IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster)
    (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI)
    (Ds : backend.Data) (ms : MetaCI) (R' : IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  -- (S6) the files maybe torn: a backend file, the member's WAL directory, the revival's open
  (nt = false → D ≠ ∅ ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧ storage.snapOpensOk) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗
      ⌜a.dir = cfg.DedicatedWALDir' ∧ a.dir ≠ [] ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧
        Fs.PathFits a.dir ∧ (uint.Z m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) ∧ metaIs D m0 ∧
        ms.1 = σ.base.index' ∧ (uint.Z m0.1 < uint.Z σ.base.index' → metaIs Ds ms)⌝ ∗
      backend.fileHolds (config.backendPathOf cfg.DataDir') D ∗
      (⌜m0.1 = W64 0⌝ ∨ □ srvCIPair cl m0.1 m0.2) ∗
      Fw a id cid σ Hs ∗ walAreaHeld a qp ∗
      (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
        snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R') ∗
      □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗ ⌜ms.1 = W64 0⌝ ∨ □ srvCIPair cl ms.1 ms.2) ∗
      -- (S6) the torn law's input, and the revival's take
      □ Ph cfg.DataDir' ∗
      (∀ j : w64, ⌜uint.Z m0.1 < uint.Z j ∧ uint.Z σ.base.index' < uint.Z j⌝ -∗ Tk j -∗ £ 1 -∗
        |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF),
          snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Dj Rj ∗
          ⌜metaIs Dj (j, metaTermOf Dj)⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair cl j (metaTermOf Dj))) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err ≠ GoInterface.nil⌝ ∨
      (⌜err = GoInterface.nil⌝ ∗ walAreaHeld a qp ∗ Fw a id cid σ Hs ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data),
          bkl ↦ bk ∗ ⌜(bk.beExist' = false → D = ∅) ∧ bootBackendDataR γA Dn⌝ ∗
          (∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1)
            ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) ∗
          bootBackendRowsR cfg bk γA cil d cl ∗ bootBackendNew cl N γA d Dn ∗ backend.wbTok d.γB ∗
          ((⌜uint.Z σ.base.index' ≤ uint.Z m0.1 ∧ Dn = D ∧ γA.m0 = m0⌝ ∗
              (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
                snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R')) ∨
           (⌜uint.Z m0.1 < uint.Z σ.base.index' ∧ Dn = Ds ∧ γA.m0 = ms⌝ ∗ R' ∗
              renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index')
                (config.backendPathOf cfg.DataDir')))) ∨
      -- (S6) the files torn: a snapshot at a pair above the files' base index
      (⌜err = GoInterface.nil ∧ nt = false⌝ ∗ walAreaHeld a qp ∗ walFilesTorn a id cid σ Hs ∗
        ∃ (bk : bootstrappedBackend) (s : w64 × w64), bkl ↦ bk ∗ ⌜uint.Z σ.base.index' < uint.Z s.1⌝ ∗
          ∃ co : Option CSC, ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some s.1, some s.2, []⟩, []⟩) }}

/-- **The non-torn restart arm is `bootstrapBackend.spec`'s** (its instance at `nt`, `walFilesR`, the torn input and
token trivial: the revival's take given for free, the torn outcome refuted by `nt`). -/
theorem bootstrapBackend.specRestartAt_R (h : bootstrapBackend.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specRestartAt (GF := GF) (hG := hG) true walFilesR (fun _ => iprop(True))
      (fun _ => iprop(False)) := by
  intro _ _ cfg N cl a id cid σ Hs qp D m0 Ds ms R' h1 h2 h3 h4 _
  iintro %Φ ⟨#Hpkg, #Hzlg, Hfg, #Hvoff, #Htp, %hprem, Hfile, #Hpr0, Hfiles, Harea, HRS, #HRSp, -, -⟩ HΦ
  wp_apply (h cfg true (some ⟨a, id, cid, σ, Hs, qp, D, m0, Ds, ms, R'⟩) N cl h1 h2 h3 h4)
    $$ [Hfg Hfile Hfiles Harea HRS] as %bkl %err Hr
  · try dsimp only
    iframe Hfg Hfile Hfiles Harea HRS; try iframe #
    ipureintro; exact hprem
  try dsimp only
  iapply HΦ
  icases Hr with (Hr | Hr)
  · ileft; iexact Hr
  · iright; ileft; iexact Hr

/-- **The torn arm's obligation** (see the file header): `bootstrapBackend`'s restart arm on files that may be torn.
Not proved; what is left of the crash contract's case 1 besides its WAL area's facts
(`notes/bootstrap-restart-s5.md`, the seventh session's handoff).

**False of Go as stated; nothing may discharge it** (S6's inventory, 2026-12-03, #50 7372079009,
`notes/bootstrap-restart-s6.md`): a received snapshot at `j` above the commit is saved (`SaveSnapshot`, synced), the
next `Save` (commit ≥ `j`) is torn; on restart `ValidSnapshotEntries` keeps `j`, `recoverSnapshot` renames
`<j>.snap.db` onto `db`, and `bootstrapBackend` succeeds with the snapshot at `j`, not at `σ.base` as this post says
(the restart then `Fatal`s in `openWALFromSnapshot`: a safe run, so the crash contract is not refuted). Until S6
restates it (P1: a torn success case at a dangling pair; approved, #50 7372090987), `wp_bootstrapCrashContract`,
proved over it, says nothing about torn crashes. (S6) Its replacement for the crash contract's case 1 is
`bootstrapBackend.specRestartT` (below, proved), which the core takes at P3; until then both cases still take this
hypothesis, and case 2 keeps it until its handle is decided (F2). (S6, the fold of P1) `specRestartAt`'s instance at
`nt` with the torn input and token trivial, as before the fold: the same statement (the take given for free, the
torn outcome refuted by `nt`). -/
abbrev bootstrapBackend.tornObl : Prop :=
  bootstrapBackend.specRestartAt (GF := GF) (hG := hG) true walFilesRT (fun _ => iprop(True)) (fun _ => iprop(False))

/-- (bootstrap restart S6, 2026-12-03, P1: `notes/bootstrap-restart-s6.md`) **`bootstrapBackend`'s restart arm on the
crash contract's files, maybe torn** (`walFilesRT`), for the member's snapshot directory of names `γd`: the torn input
the directory's handle (at the data directory), the revival's token `snapSaved γd` (`specRestartAt`'s instance, as
`recoverSnapshot.specT` is `recoverSnapshot.specAt`'s). It replaces `bootstrapBackend.tornObl` (false of Go as stated)
for the crash contract's first case. Proved: `bootstrapBackend.wp_proofRestartT`. -/
abbrev bootstrapBackend.specRestartT : Prop :=
  ∀ (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF),
    bootstrapBackend.specRestartAt (GF := GF) (hG := hG) false walFilesRT
      (fun dd => snapDirInvH (config.snapDirOf dd) γd img Rm) (snapSaved γd)

end spec

end EtcdGrove
end Perennial
