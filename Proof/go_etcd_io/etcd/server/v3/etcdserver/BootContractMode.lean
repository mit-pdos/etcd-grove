/-
**`bootstrap`'s first-start contract at one read mode** (#34, 2026-12-28). `bootstrapContractF` (`InvBoot.lean`) asks
for `bootOk` at every read mode `rd` of the store's metadata (`ApplyNames.rd`: whether the holder of the batch lock is
lent the backend's read transaction). `bootstrap` is proved at `rd = true` only (`bootstrapBackend.metaSnap_rdTrue`),
and `NewServer` uses the contract at that one mode. So `NewServer.specGAtA` takes the contract at `true`; the contract
at every mode gives it (`bootstrapContractFAt_of`). (2026-12-27) Until then at `!ρ.rd.kv.au`, `false` with auth on: the
auth store's writes lend the post-lock hook no read. They need none: the hook reads the backend only at a 0 consistent
index, and an auth entry is applied after the bootstrap entries (`hookRdOk`, `hookAt_runNZ`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **`bootstrapContractF` at the read mode `rd`** (see the file header), and at the start condition `Fr`: a caller with a
discovery service takes `bootCfgNew`, and gives what `bootstrap` needs of the service (`bootSrc`) as the frame `R`. -/
def bootstrapContractFAt (rd : Bool) (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat)
    (dir : w64 → List GoString)
    (Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop := bootCfgFresh) : IProp GF :=
  iprop(□ ∀ (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
      ({{ R ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜bootCfgOk cfg ∧ Fr cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧
          storage.dbOpensOk⌝ ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        wal.bootRes cfg ∗
        srvTermPos γ.cl ∗
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
        R ∗ (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
          bootOk cfg γ id ctxs N dir b (Lk := Lk) (rd := rd) (Ir := Ir)) }}))

instance bootstrapContractFAt_persistent (rd : Bool) (R : IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat)
    (dir : w64 → List GoString)
    (Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop) :
    Persistent (bootstrapContractFAt (GF := GF) rd R cfg U γ id ctxs N dir Fr) := by
  unfold bootstrapContractFAt; infer_instance

/-- The contract at every read mode gives it at each. -/
theorem bootstrapContractFAt_of (rd : Bool) (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat)
    (dir : w64 → List GoString) {Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop} :
    bootstrapContractF (GF := GF) R cfg U γ id ctxs N dir Fr ⊢
      bootstrapContractFAt (GF := GF) rd R cfg U γ id ctxs N dir Fr := by
  iintro #H
  iunfold bootstrapContractF at H
  iunfold bootstrapContractFAt
  imodintro
  iintro %Lk %Ir
  iapply H $$ %Lk %Ir %rd

/-- `bootstrapContract` (every mode, no frame) gives it at each mode and any frame. -/
theorem bootstrapContractFAt_ofC (rd : Bool) (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat)
    (dir : w64 → List GoString) {Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → Prop} :
    bootstrapContract (GF := GF) cfg U γ id ctxs N dir Fr ⊢
      bootstrapContractFAt (GF := GF) rd R cfg U γ id ctxs N dir Fr :=
  (bootstrapContractF_of R cfg U γ id ctxs N dir).trans (bootstrapContractFAt_of rd R cfg U γ id ctxs N dir)

/-- **The contract with no frame is the contract at any frame `R`**, framed around the call. -/
theorem bootstrapContractFAt_frame (rd : Bool) (R : IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat)
    (dir : w64 → List GoString) :
    bootstrapContractFAt (GF := GF) rd iprop(emp) cfg U γ id ctxs N dir ⊢
      bootstrapContractFAt (GF := GF) rd R cfg U γ id ctxs N dir := by
  iintro #H
  iunfold bootstrapContractFAt at H
  iunfold bootstrapContractFAt
  imodintro
  iintro %Lk %Ir %Φ !> ⟨HR, Hpre⟩ HΦ
  iapply H $$ %Lk %Ir [Hpre] [HR HΦ]
  · isplitr
    · iempintro
    iexact Hpre
  iintro !> %b %err ⟨-, Hpost⟩
  iapply HΦ
  isplitl [HR]
  · iexact HR
  iexact Hpost

end defs

end EtcdGrove
end Perennial
