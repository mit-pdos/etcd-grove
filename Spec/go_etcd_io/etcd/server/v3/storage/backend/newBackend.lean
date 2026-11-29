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
    (D : Data) (W Pk K : BNames → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      -- (premise fixes 6, D2a) the logger nil (replaced by `zap.NewNop()`) or a zap logger
      zapLoggerOrNil cfg.Logger' ∗
      fileHolds cfg.Path' D ∗
      -- (S3e) `Mlock` off (bbolt's proved `Open` does not model `mlock`); no `Timeout` and an mmap
      -- size `mmapSize` accepts (`Open` has then no error of its own, `bbolt.optsNoErr`)
      ⌜P.Wf ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
        sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
      hooksOk P W Pk cfg.Hooks' ∗
      -- (sweep repairs 1, B4) `ETCD_VERIFY` off (the new backend's `isBackend` carries it)
      ⌜EtcdVerifyOff⌝ ∗
      (∀ γ : BNames, hkOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ) ∗
      threadTok }}
    (App (Val (@! newBackend)) (Val #cfg))
  {{ (r : val), RET r; (∃ (b : Loc) (γ : BNames), ⌜r = #b⌝ ∗ newPostK γ P W Pk K b D ∗
        hooksAt b cfg.Hooks' ∗ bFile γ cfg.Path' ∗
        -- (S5, 2026-11-18) the claim on the file's name, the caller's (`bPath`)
        bPath γ.db cfg.Path' ∗ threadTok) ∨
      -- (2026-11-08) a panic only where bbolt's `Open` failed (`dbOpenOk`, `Open_kv`'s)
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }}


/-- (G1 (β), 2026-11-29) **`newBackend` in crash mode** (`backend.newBackend.spec`'s triple at the crash tag): the file is the
caller's, held as bbolt's settled durable file `i0` of `D` in the caller's own invariant and reached through its
atomic update; `cfg.UnsafeNoFsync` is off (bbolt's `Open.specC` needs a syncing database). bbolt's `Open`
consumes the file at its commit point and gives its crash record, which goes, with the client's payload
`KB D D`, into the backend's commit invariant in crash mode (`cmtInvK … i0 KB`, through a handoff invariant
allocated at that commit point, so that the record is never in a local frame). Post: `backend.newBackend.spec`'s at the tag
`some i0` (`newPostKM`: its stop channels at the tag), the commit invariant (for the opener's keep, T7's
`memberBackend.law`), and the update's `Qc`. -/
abbrev backend.newBackend.specK : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : BackendConfig) (P : BParams)
    (D : Data) (W Pk K : BNames → IProp GF) (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (hKB : kbStepK KB) (Qc : IProp GF),
  cfg.UnsafeNoFsync' = false →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      zapLoggerOrNil cfg.Logger' ∗
    -- (G1 (β), the crash-mode constructor) the file `i0` named `cfg.Path`: the claim on the name (`nameAtF`), and
    -- the file itself, held in the caller's invariant as a settled durable database of `D`, reached through the
    -- caller's atomic update (bbolt's `Open.specC` takes it at its commit point; the update's `COMM` gives `Qc`)
    onFs (nameAtF cfg.Path' i0) ∗
      AU <{ onFs (bbolt.fileHoldsMDurC i0 D) }> @ ⊤ \ ↑(dbNs cfg.Path'), ∅ <{ ⌜True⌝, COMM Qc }> ∗
    -- the client's crash payload at `(D, D)`, kept beside bbolt's crash record in the commit invariant
    KB D D ∗
      ⌜P.Wf ∧ P.limit = cfg.BatchLimit' ∧ cfg.Mlock' = false ∧ cfg.Timeout' = W64 0 ∧
        sint.Z cfg.MmapSize' ≤ 0xFFFFFFFFFFFF⌝ ∗
      hooksOk P W Pk cfg.Hooks' ∗
      ⌜EtcdVerifyOff⌝ ∗
      (∀ γ : BNames, hkOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ) ∗
      threadTok }}
    (App (Val (@! newBackend)) (Val #cfg))
  {{ (r : val), RET r; (∃ (b : Loc) (γ : BNames), ⌜r = #b⌝ ∗
        newPostKM γ P W Pk K b D (some i0) ∗ cmtInvK γ P (W γ) (Pk γ) i0 KB ∗
        hooksAt b cfg.Hooks' ∗ bFile γ cfg.Path' ∗ bPath γ.db cfg.Path' ∗ threadTok ∗ Qc) ∨
      ⌜¬ dbOpenOk ∧ ∃ p : val, r = PanicV p⌝ }}

end spec

end EtcdGrove
end Perennial
