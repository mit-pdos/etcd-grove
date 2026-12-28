/-
`newBackend` (`backend.go`). `newBackend(bcfg)`: bbolt's options built from the configuration,
the database at `bcfg.Path` opened (bbolt's `Open`; on an error `lg.Panic`), the backend's
structure, its batch transaction (`newBatchTxBuffered`: its first commit begins bbolt's
transactions), the hooks set, the periodic committer `run` started on a goroutine. Lean-first
(no Rocq counterpart); 2026-10-17, branch `construct` (`notes/STATUS.md`, "Item 6").

The pre: the backend package's facts, `boltOpenOptions` (a package fact not yet in
`backendInit`: `BboltOptions.lean`), the configuration's logger nil (Go replaces it by
`zap.NewNop()`) or a zap logger (`zapLoggerOrNil`), the database file's contents `D` (`fileHolds`; a new member's
file: `D = ∅`), the parameters `P` (`P.Wf`, the configuration's batch limit), the hooks'
contract of the configuration's hooks (`hooksOk`: given the backend later; `hooksOk_nil` for no
hooks), and the creator's batch-lock resources `W γ`, `Pk γ`, made from the client's half of the
hook's own keys once the backend's ghost names `γ` exist. The post: the backend (`newPost`), or a
panic (bbolt's `Open` failed: `lg.Panic`). Stated at `HasLC.hasLC` (the `run` goroutine's spec
is).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvNew
public import Perennial.ProgramLogic.Bounds
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BboltOptions
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `newBackend(bcfg)`: a backend over the database file's data `D`, or a panic. (D22 receiver
epochs, S8a, 2026-10-24) The creator's batch-lock step takes the fresh backend's payment rights
(`bFresh`) and gives `K` in their place (`newPostK`). (2026-11-06, `notes/begin-tok-plan.md`) Under
`[ThreadBoundLe GF (2 ^ 29)]` (`bbolt.Open_kv`'s); the caller's `threadTok` pays for the first read
transaction, and the `run` goroutine's fork token comes back to it on success. (S3e, 2026-11-17)
Under `[ReceiptBoundLe GF (2 ^ 60)]` too (bbolt's `2 ^ 62`, and the buffers' receipt, `bufRc`, 2026-11-22), and with `cfg.Mlock` false (bbolt's proved `Open`'s); the
panic case no longer happens (`Open_kv` has no error), but is kept in the statement. -/
abbrev backend.newBackend.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : BackendConfig) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF)
    -- (G1 (β), 2026-11-29) the backend's mode (plain, or crash mode over the file `i0` with the client's payload)
    -- and, in crash mode, what the caller's atomic update over the file gives at its commit (`Qc`) and after the
    -- open (`Qo`), at the outcome; (hNS H7, N4) the mode without the file's inode (`BModeF`), which the open fixes
    (md : BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    -- (backend-il item (i), ledger 2026-12-12 "the backend opener at a caller's `Pr` and `Hk`"; I-B, I-L) the batch
    -- lock's view-indexed resource `Pr γ` (initially at `rbData P D`, from the fresh-names update) and the hooks'
    -- certificate `Hk γ`; the update gives the commit invariant's private row and law at them (`kbIcMR`)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      -- (premise fixes 6, D2a) the logger nil (replaced by `zap.NewNop()`) or a zap logger
      zapLoggerOrNil cfg.Logger' ∗
      newFileM cfg.Path' cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      -- (S3e) `Mlock` off (bbolt's proved `Open` does not model `mlock`); no `Timeout` and an mmap
      -- size `mmapSize` accepts (`Open` has then no error of its own, `bbolt.optsNoErr`)
      ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
        sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
      hooksOk P W Pk cfg.Hooks' Pr Hk ∗
      -- (sweep repairs 1, B4) `ETCD_VERIFY` off (the new backend's `isBackend` carries it)
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ ∗
        kbIcMR P W Pk (md.at i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
      threadTok }}
    (App (Val (@! newBackend)) (Val #cfg))
  {{ (r : val), RET r; (∃ (b : Loc) (γ : BNames) (i0 : Fs.Ino), ⌜r = #b⌝ ∗ newPostKM γ P W Pk K b D (md.at i0).tagOf Pr Hk ∗
        hooksAt b cfg.Hooks' ∗ bFile γ cfg.Path' ∗ threadTok ∗
        -- (G1 (β)) in crash mode, the commit invariant, `Qc` and the name's directory side; plain, (S5,
        -- 2026-11-18) the claim on the file's name (`bPath`) and (KC-15) `dbOpts` when it syncs
        newOutM cfg.Path' γ P W Pk cfg.UnsafeNoFsync' Qo i0 md Pr Hk) ∨
      -- (2026-11-08) a panic only where bbolt's `Open` failed (`dbOpenOk`, `Open_kv`'s)
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }}

/-- (I-B, W06) `backend.newBackend.spec` preserving idle `rbOwnIn` (`newPostKMIn`). -/
abbrev backend.newBackend.specIn : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : BackendConfig) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF)
    (md : BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      zapLoggerOrNil cfg.Logger' ∗
      newFileM cfg.Path' cfg.UnsafeNoFsync' D Qc Qo P W Pk md ∗
      ⌜P.WfAt D ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
        sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
      hooksOk P W Pk cfg.Hooks' Pr Hk ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      (∀ (i0 : Fs.Ino) (γ : BNames), hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ ∗
        kbIcMR P W Pk (md.at i0) γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
      threadTok }}
    (App (Val (@! newBackend)) (Val #cfg))
  {{ (r : val), RET r; (∃ (b : Loc) (γ : BNames) (i0 : Fs.Ino), ⌜r = #b⌝ ∗ newPostKMIn γ P W Pk K b D (md.at i0).tagOf Pr Hk ∗
        hooksAt b cfg.Hooks' ∗ bFile γ cfg.Path' ∗ threadTok ∗
        newOutM cfg.Path' γ P W Pk cfg.UnsafeNoFsync' Qo i0 md Pr Hk) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }}


end spec

end EtcdGrove
end Perennial
